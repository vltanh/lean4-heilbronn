module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpppmpmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(285409/500000)), ((21139/200000),(130979/250000)), ((115839/250000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((230809/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((9899/40000),(181481/250000)), ((212863/1000000),(160913/250000)), ((50799/200000),(907/1000)), ((45259/100000),(883379/1000000)), ((159939/200000),(1)), ((119863/1000000),(299699/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(375512644039/500000000000)⟩, ⟨areaIndex (2,3,5),false,(239226973/250000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,9),false,(116265529759/250000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (375512644039/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (239226973/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (116265529759/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 9 1 4 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 9 1 3 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 5 1 2 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 8 0 1 4 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,8,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,4,8,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def terms18 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (1,2,4) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,2,8) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,4,5) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,4,9) 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 2 4 1 3 5 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation29 : Relation := .fan (2,3,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 1 7 2 3 5 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 2 4 1 5 7 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (2,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .affine (1,2,4,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation36 : Relation := .fan (0,3,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   clause18_holds S hbox hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 42, 9],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[48, 32, 47, 38, 7],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩,
   .regular ⟨.polynomial 2,[41, 34, 39, 38, 4],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 20, 36, 32, 6],⟨areaIndex (2,3,8),true,(205051/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[50, 16, 47, 35, 11],⟨areaIndex (1,4,5),true,(26709/250000)⟩⟩, .regular ⟨.polynomial 5,[50, 14, 46, 30, 5],⟨areaIndex (0,4,8),true,(120487/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 15, 37, 31, 6],⟨areaIndex (1,4,8),true,(120487/1000000)⟩⟩, .regular ⟨.polynomial 7,[5, 31, 48, 44, 9],⟨areaIndex (0,2,9),true,(102073/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 18, 48, 39, 15],⟨areaIndex (1,7,9),true,(103717/1000000)⟩⟩, .regular ⟨.polynomial 9,[46, 27, 40, 37, 9],⟨areaIndex (1,3,9),true,(48727/500000)⟩⟩,
   .regular ⟨.polynomial 10,[21, 8, 40, 51, 3, 50, 9],⟨areaIndex (1,4,7),true,(60983/500000)⟩⟩, .regular ⟨.polynomial 11,[30, 48, 4, 39, 44, 35, 15],⟨areaIndex (2,8,9),true,(109241/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(109241/1000000)⟩, ⟨areaIndex (1,4,7),true,(60983/500000)⟩, ⟨areaIndex (1,3,9),true,(48727/500000)⟩,
   ⟨areaIndex (1,7,9),true,(103717/1000000)⟩, ⟨areaIndex (0,2,9),true,(102073/1000000)⟩, ⟨areaIndex (1,4,8),true,(120487/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(120487/1000000)⟩, ⟨areaIndex (1,4,5),true,(26709/250000)⟩, ⟨areaIndex (2,3,8),true,(205051/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[51, 29, 37, 47, 50, 32, 13],⟨areaIndex (1,4,8),true,(121679/1000000)⟩⟩, .regular ⟨.polynomial 13,[59, 21, 54, 43, 11, 24, 15],⟨areaIndex (0,7,8),true,(93129/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 21, 23],⟨areaIndex (0,8,9),false,(13333/20000)⟩⟩, .regular ⟨.polynomial 15,[2, 17, 24],⟨areaIndex (1,8,9),false,(339813/500000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 41, 35],⟨areaIndex (2,3,4),true,(391051/1000000)⟩⟩, .regular ⟨.polynomial 17,[42, 5, 26],⟨areaIndex (2,4,9),true,(295241/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[45],⟨areaIndex (2,4,9),false,(721/1000)⟩⟩, .regular ⟨.polynomial 19,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 19,[49],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (2,4,5),false,(608949/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[49],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[8, 31, 63, 9, 70, 61, 60],⟨areaIndex (1,2,7),true,(118947/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(118947/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(608949/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,9),false,(721/1000)⟩,
   ⟨areaIndex (2,4,9),true,(295241/1000000)⟩, ⟨areaIndex (2,3,4),true,(391051/1000000)⟩, ⟨areaIndex (1,8,9),false,(339813/500000)⟩,
   ⟨areaIndex (0,8,9),false,(13333/20000)⟩, ⟨areaIndex (0,7,8),true,(93129/1000000)⟩, ⟨areaIndex (1,4,8),true,(121679/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[28, 43, 11, 57, 61, 52, 6],⟨areaIndex (2,8,9),true,(156093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,5, false⟩,[9, 33, 16, 55, 20, 38, 37],⟨areaIndex (4,5,7),true,(24069/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[6, 43, 48, 22, 23, 29],⟨areaIndex (1,3,8),false,(143421/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[5, 1, 50, 53, 4, 6],⟨areaIndex (3,4,7),false,(136877/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[9, 37, 3, 53, 20, 35],⟨areaIndex (0,8,9),false,(319959/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[10, 38, 4, 54, 35, 34],⟨areaIndex (1,2,8),false,(9933/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[2, 41, 45, 49, 66, 19],⟨areaIndex (1,4,8),true,(693/5000)⟩⟩, .regular ⟨.polynomial 21,[7, 20, 57],⟨areaIndex (1,2,4),true,(333913/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 62, 53],⟨areaIndex (1,2,8),true,(304947/1000000)⟩⟩, .regular ⟨.polynomial 23,[59, 56, 7],⟨areaIndex (2,4,5),true,(61269/200000)⟩⟩,
   .regular ⟨.polynomial 24,[59, 9, 43],⟨areaIndex (2,4,9),true,(342093/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 25, 72, 71, 37],⟨areaIndex (1,2,3),true,(108557/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(108557/1000000)⟩, ⟨areaIndex (2,4,9),true,(342093/1000000)⟩, ⟨areaIndex (2,4,5),true,(61269/200000)⟩,
   ⟨areaIndex (1,2,8),true,(304947/1000000)⟩, ⟨areaIndex (1,2,4),true,(333913/1000000)⟩, ⟨areaIndex (1,4,8),true,(693/5000)⟩,
   ⟨areaIndex (1,2,8),false,(9933/15625)⟩, ⟨areaIndex (0,8,9),false,(319959/500000)⟩, ⟨areaIndex (3,4,7),false,(136877/250000)⟩,
   ⟨areaIndex (1,3,8),false,(143421/250000)⟩, ⟨areaIndex (4,5,7),true,(24069/200000)⟩, ⟨areaIndex (2,8,9),true,(156093/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 25,[72, 66, 70, 5, 9],⟨areaIndex (1,4,7),true,(33743/250000)⟩⟩, .regular ⟨.polynomial 3,[1, 54, 70, 66, 40],⟨areaIndex (2,3,8),true,(12859/62500)⟩⟩,
   .regular ⟨.polynomial 26,[74, 49, 1, 57, 10],⟨areaIndex (1,4,8),true,(140809/1000000)⟩⟩, .regular ⟨.polynomial 7,[37, 4, 80, 76, 41],⟨areaIndex (0,2,9),true,(27209/250000)⟩⟩,
   .regular ⟨.polynomial 27,[75, 65, 57, 8, 73, 6, 17],⟨areaIndex (1,5,8),true,(251131/1000000)⟩⟩, .regular ⟨.polynomial 16,[3, 66, 60],⟨areaIndex (2,3,4),true,(6121/15625)⟩⟩,
   .regular ⟨.polynomial 18,[8],⟨areaIndex (2,4,9),false,(138731/200000)⟩⟩, .support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [10, 16] ⟨areaIndex (1,2,3),true,(133937/1000000)⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(9504/15625)⟩⟩, .regular ⟨.polynomial 20,[11],⟨areaIndex (2,3,4),false,(138731/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[17, 54, 86, 32, 93, 13, 83],⟨areaIndex (1,2,7),true,(61901/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[17, 68, 77, 0, 42, 13, 60],⟨areaIndex (4,5,7),true,(63117/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(63117/500000)⟩, ⟨areaIndex (1,2,7),true,(61901/500000)⟩, ⟨areaIndex (2,3,4),false,(138731/200000)⟩,
   ⟨areaIndex (2,4,5),false,(9504/15625)⟩, ⟨areaIndex (1,2,3),true,(133937/1000000)⟩, ⟨areaIndex (2,4,9),false,(138731/200000)⟩,
   ⟨areaIndex (2,3,4),true,(6121/15625)⟩, ⟨areaIndex (1,5,8),true,(251131/1000000)⟩, ⟨areaIndex (0,2,9),true,(27209/250000)⟩,
   ⟨areaIndex (1,4,8),true,(140809/1000000)⟩, ⟨areaIndex (2,3,8),true,(12859/62500)⟩, ⟨areaIndex (1,4,7),true,(33743/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[52, 67, 9, 81, 85, 76, 13],⟨areaIndex (2,8,9),true,(17071/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[52, 66, 8, 82, 5, 78],⟨areaIndex (2,3,8),true,(208127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[23, 65, 80, 84, 86, 11],⟨areaIndex (1,4,7),true,(135331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[31, 68, 73, 1, 7, 54],⟨areaIndex (1,3,8),false,(285163/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 4, 75, 78, 6, 31],⟨areaIndex (3,4,7),false,(528327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[10, 62, 4, 78, 13, 60],⟨areaIndex (0,8,9),false,(629541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[11, 63, 5, 79, 60, 59],⟨areaIndex (1,2,8),false,(315093/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[12, 64, 6, 80, 9, 83],⟨areaIndex (2,3,8),false,(495187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[3, 67, 71, 75, 92, 5],⟨areaIndex (1,4,8),true,(2281/15625)⟩⟩, .regular ⟨.polynomial 21,[10, 6, 83],⟨areaIndex (1,2,4),true,(352133/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 88, 79],⟨areaIndex (1,2,8),true,(154901/500000)⟩⟩, .regular ⟨.polynomial 29,[9, 84, 78],⟨areaIndex (2,3,4),true,(394127/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(394127/1000000)⟩, ⟨areaIndex (1,2,8),true,(154901/500000)⟩, ⟨areaIndex (1,2,4),true,(352133/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(2281/15625)⟩, ⟨areaIndex (2,3,8),false,(495187/1000000)⟩, ⟨areaIndex (1,2,8),false,(315093/500000)⟩,
   ⟨areaIndex (0,8,9),false,(629541/1000000)⟩, ⟨areaIndex (3,4,7),false,(528327/1000000)⟩, ⟨areaIndex (1,3,8),false,(285163/500000)⟩,
   ⟨areaIndex (1,4,7),true,(135331/1000000)⟩, ⟨areaIndex (2,3,8),true,(208127/1000000)⟩, ⟨areaIndex (2,8,9),true,(17071/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 23,[86, 83, 12],⟨areaIndex (2,4,5),true,(156117/500000)⟩⟩, .regular ⟨.polynomial 24,[86, 12, 70],⟨areaIndex (2,4,9),true,(35671/100000)⟩⟩,
   .regular ⟨.polynomial 25,[98, 92, 96, 5, 10],⟨areaIndex (1,4,7),true,(136971/1000000)⟩⟩, .regular ⟨.polynomial 26,[99, 74, 0, 82, 10],⟨areaIndex (1,4,8),true,(146273/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[62, 2, 105, 101, 66],⟨areaIndex (0,2,9),true,(110403/1000000)⟩⟩, .regular ⟨.polynomial 10,[76, 63, 95, 106, 1, 105, 11],⟨areaIndex (1,4,7),true,(13829/100000)⟩⟩,
   .regular ⟨.polynomial 30,[95, 96, 83, 19, 88, 100, 10],⟨areaIndex (1,5,7),true,(51497/250000)⟩⟩, .regular ⟨.polynomial 27,[102, 92, 84, 9, 100, 6, 21],⟨areaIndex (1,5,8),true,(265843/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 93, 98, 7, 0, 94, 74],⟨areaIndex (5,7,8),true,(4699/50000)⟩⟩, .regular ⟨.polynomial 32,[92, 90, 0],⟨areaIndex (2,5,8),true,(13999/50000)⟩⟩,
   .regular ⟨.polynomial 18,[9],⟨areaIndex (2,4,9),false,(343883/500000)⟩⟩, .support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [12, 19] ⟨areaIndex (1,2,3),true,(68543/500000)⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(68543/500000)⟩, ⟨areaIndex (2,4,9),false,(343883/500000)⟩, ⟨areaIndex (2,5,8),true,(13999/50000)⟩,
   ⟨areaIndex (5,7,8),true,(4699/50000)⟩, ⟨areaIndex (1,5,8),true,(265843/1000000)⟩, ⟨areaIndex (1,5,7),true,(51497/250000)⟩,
   ⟨areaIndex (1,4,7),true,(13829/100000)⟩, ⟨areaIndex (0,2,9),true,(110403/1000000)⟩, ⟨areaIndex (1,4,8),true,(146273/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(136971/1000000)⟩, ⟨areaIndex (2,4,9),true,(35671/100000)⟩, ⟨areaIndex (2,4,5),true,(156117/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(605873/1000000)⟩⟩, .regular ⟨.polynomial 20,[12],⟨areaIndex (2,3,4),false,(343883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[20, 82, 114, 60, 121, 15, 111],⟨areaIndex (1,2,7),true,(125027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[20, 96, 105, 0, 70, 14, 88],⟨areaIndex (4,5,7),true,(25479/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[80, 95, 12, 109, 113, 104, 14],⟨areaIndex (2,8,9),true,(17527/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[80, 94, 9, 110, 5, 106],⟨areaIndex (2,3,8),true,(208423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[58, 95, 8, 0, 6, 81],⟨areaIndex (1,3,8),false,(568933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[6, 3, 102, 105, 5, 58],⟨areaIndex (3,4,7),false,(130899/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[9, 89, 3, 105, 15, 87],⟨areaIndex (0,8,9),false,(39199/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[10, 90, 4, 106, 87, 86],⟨areaIndex (1,2,8),false,(314469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[11, 91, 5, 107, 8, 110],⟨areaIndex (2,3,8),false,(489191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[3, 94, 98, 102, 119, 17],⟨areaIndex (1,4,8),true,(147829/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(147829/1000000)⟩, ⟨areaIndex (2,3,8),false,(489191/1000000)⟩, ⟨areaIndex (1,2,8),false,(314469/500000)⟩,
   ⟨areaIndex (0,8,9),false,(39199/62500)⟩, ⟨areaIndex (3,4,7),false,(130899/250000)⟩, ⟨areaIndex (1,3,8),false,(568933/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(208423/1000000)⟩, ⟨areaIndex (2,8,9),true,(17527/100000)⟩, ⟨areaIndex (4,5,7),true,(25479/200000)⟩,
   ⟨areaIndex (1,2,7),true,(125027/1000000)⟩, ⟨areaIndex (2,3,4),false,(343883/500000)⟩, ⟨areaIndex (2,4,5),false,(605873/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 21,[9, 18, 110],⟨areaIndex (1,2,4),true,(356317/1000000)⟩⟩, .regular ⟨.polynomial 22,[10, 115, 106],⟨areaIndex (1,2,8),true,(311027/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 111, 105],⟨areaIndex (2,3,4),true,(394423/1000000)⟩⟩, .regular ⟨.polynomial 23,[113, 110, 11],⟨areaIndex (2,4,5),true,(62679/200000)⟩⟩,
   .regular ⟨.polynomial 24,[113, 11, 97],⟨areaIndex (2,4,9),true,(36127/100000)⟩⟩, .regular ⟨.polynomial 7,[87, 0, 130, 126, 91],⟨areaIndex (0,2,9),true,(110891/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[101, 88, 120, 131, 6, 130, 9],⟨areaIndex (1,4,7),true,(139041/1000000)⟩⟩, .regular ⟨.polynomial 30,[120, 121, 108, 16, 21, 125, 8],⟨areaIndex (1,5,7),true,(208931/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[127, 117, 109, 7, 125, 4, 18],⟨areaIndex (1,5,8),true,(67289/250000)⟩⟩, .regular ⟨.polynomial 31,[1, 118, 123, 5, 0, 119, 99],⟨areaIndex (5,7,8),true,(94869/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[117, 115, 0],⟨areaIndex (2,5,8),true,(280869/1000000)⟩⟩, .regular ⟨.polynomial 18,[7],⟨areaIndex (2,4,9),false,(137321/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(137321/200000)⟩, ⟨areaIndex (2,5,8),true,(280869/1000000)⟩, ⟨areaIndex (5,7,8),true,(94869/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(67289/250000)⟩, ⟨areaIndex (1,5,7),true,(208931/1000000)⟩, ⟨areaIndex (1,4,7),true,(139041/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(110891/1000000)⟩, ⟨areaIndex (2,4,9),true,(36127/100000)⟩, ⟨areaIndex (2,4,5),true,(62679/200000)⟩,
   ⟨areaIndex (2,3,4),true,(394423/1000000)⟩, ⟨areaIndex (1,2,8),true,(311027/1000000)⟩, ⟨areaIndex (1,2,4),true,(356317/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [10, 17] ⟨areaIndex (1,2,3),true,(138051/1000000)⟩, .regular ⟨.polynomial 20,[10],⟨areaIndex (2,4,5),false,(605577/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10],⟨areaIndex (2,3,4),false,(137321/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[18, 107, 139, 85, 146, 13, 136],⟨areaIndex (1,2,7),true,(125329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[18, 121, 130, 0, 95, 12, 113],⟨areaIndex (4,5,7),true,(25527/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[105, 120, 17, 134, 138, 129, 12],⟨areaIndex (2,8,9),true,(176693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[105, 119, 9, 135, 5, 131],⟨areaIndex (2,3,8),true,(104257/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[83, 120, 8, 0, 6, 106],⟨areaIndex (1,3,8),false,(70983/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[6, 3, 127, 130, 5, 83],⟨areaIndex (3,4,7),false,(522711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[9, 114, 3, 130, 15, 112],⟨areaIndex (0,8,9),false,(62669/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[10, 115, 4, 131, 112, 111],⟨areaIndex (1,2,8),false,(62869/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[11, 116, 5, 132, 8, 135],⟨areaIndex (2,3,8),false,(488009/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(488009/1000000)⟩, ⟨areaIndex (1,2,8),false,(62869/100000)⟩, ⟨areaIndex (0,8,9),false,(62669/100000)⟩,
   ⟨areaIndex (3,4,7),false,(522711/1000000)⟩, ⟨areaIndex (1,3,8),false,(70983/125000)⟩, ⟨areaIndex (2,3,8),true,(104257/500000)⟩,
   ⟨areaIndex (2,8,9),true,(176693/1000000)⟩, ⟨areaIndex (4,5,7),true,(25527/200000)⟩, ⟨areaIndex (1,2,7),true,(125329/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(137321/200000)⟩, ⟨areaIndex (2,4,5),false,(605577/1000000)⟩, ⟨areaIndex (1,2,3),true,(138051/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[3, 119, 123, 127, 144, 17],⟨areaIndex (1,4,8),true,(148213/1000000)⟩⟩, .regular ⟨.polynomial 33,[139, 15],⟨areaIndex (1,3,5),true,(694719/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 19, 136],⟨areaIndex (1,2,4),true,(35737/100000)⟩⟩, .regular ⟨.polynomial 22,[11, 141, 132],⟨areaIndex (1,2,8),true,(311329/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 137, 131],⟨areaIndex (2,3,4),true,(197257/500000)⟩⟩, .regular ⟨.polynomial 23,[139, 136, 12],⟨areaIndex (2,4,5),true,(62727/200000)⟩⟩,
   .regular ⟨.polynomial 24,[139, 12, 123],⟨areaIndex (2,4,9),true,(362693/1000000)⟩⟩, .regular ⟨.polynomial 7,[113, 0, 156, 152, 117],⟨areaIndex (0,2,9),true,(27761/250000)⟩⟩,
   .regular ⟨.polynomial 10,[127, 114, 146, 157, 7, 156, 10],⟨areaIndex (1,4,7),true,(139207/1000000)⟩⟩, .regular ⟨.polynomial 30,[146, 147, 134, 17, 22, 151, 9],⟨areaIndex (1,5,7),true,(41933/200000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 143, 135, 7, 151, 4, 19],⟨areaIndex (1,5,8),true,(269949/1000000)⟩⟩, .regular ⟨.polynomial 31,[1, 144, 149, 5, 0, 145, 125],⟨areaIndex (5,7,8),true,(95081/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(95081/1000000)⟩, ⟨areaIndex (1,5,8),true,(269949/1000000)⟩, ⟨areaIndex (1,5,7),true,(41933/200000)⟩,
   ⟨areaIndex (1,4,7),true,(139207/1000000)⟩, ⟨areaIndex (0,2,9),true,(27761/250000)⟩, ⟨areaIndex (2,4,9),true,(362693/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(62727/200000)⟩, ⟨areaIndex (2,3,4),true,(197257/500000)⟩, ⟨areaIndex (1,2,8),true,(311329/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(35737/100000)⟩, ⟨areaIndex (1,3,5),true,(694719/1000000)⟩, ⟨areaIndex (1,4,8),true,(148213/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 34,[20, 3, 146],⟨areaIndex (1,2,4),true,(11173/31250)⟩⟩, .regular ⟨.polynomial 32,[144, 142, 1],⟨areaIndex (2,5,8),true,(281081/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[8],⟨areaIndex (2,4,9),false,(137273/200000)⟩⟩, .support 35 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [2, 25] ⟨areaIndex (1,2,5),true,(4559/31250)⟩,
   .support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [12, 20] ⟨areaIndex (1,2,3),true,(138511/1000000)⟩, .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(302743/500000)⟩⟩,
   .regular ⟨.polynomial 20,[12],⟨areaIndex (2,3,4),false,(137273/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[21, 135, 167, 113, 174, 15, 164],⟨areaIndex (1,2,7),true,(125399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[21, 149, 158, 0, 123, 14, 141],⟨areaIndex (4,5,7),true,(31921/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[133, 148, 20, 162, 166, 157, 14],⟨areaIndex (2,8,9),true,(177137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[133, 147, 11, 163, 5, 159],⟨areaIndex (2,3,8),true,(208557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[134, 148, 12, 164, 7, 111],⟨areaIndex (2,5,8),false,(110509/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(110509/200000)⟩, ⟨areaIndex (2,3,8),true,(208557/1000000)⟩, ⟨areaIndex (2,8,9),true,(177137/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(31921/250000)⟩, ⟨areaIndex (1,2,7),true,(125399/1000000)⟩, ⟨areaIndex (2,3,4),false,(137273/200000)⟩,
   ⟨areaIndex (2,4,5),false,(302743/500000)⟩, ⟨areaIndex (1,2,3),true,(138511/1000000)⟩, ⟨areaIndex (1,2,5),true,(4559/31250)⟩,
   ⟨areaIndex (2,4,9),false,(137273/200000)⟩, ⟨areaIndex (2,5,8),true,(281081/1000000)⟩, ⟨areaIndex (1,2,4),true,(11173/31250)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[112, 149, 10, 1, 7, 135],⟨areaIndex (1,3,8),false,(113517/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 4, 156, 159, 6, 112],⟨areaIndex (3,4,7),false,(13063/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[11, 143, 4, 159, 18, 141],⟨areaIndex (0,8,9),false,(626581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[12, 144, 5, 160, 141, 140],⟨areaIndex (1,2,8),false,(314319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[13, 145, 6, 161, 9, 164],⟨areaIndex (2,3,8),false,(121941/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[5, 17, 158, 160, 165, 153, 151],⟨areaIndex (3,7,9),true,(62153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[4, 149, 153, 157, 174, 21],⟨areaIndex (1,4,8),true,(148297/1000000)⟩⟩, .regular ⟨.polynomial 33,[169, 19],⟨areaIndex (1,3,5),true,(694931/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[184, 180, 2],⟨areaIndex (0,3,9),true,(155153/500000)⟩⟩, .regular ⟨.polynomial 21,[13, 24, 167],⟨areaIndex (1,2,4),true,(178803/500000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 172, 163],⟨areaIndex (1,2,8),true,(311399/1000000)⟩⟩, .regular ⟨.polynomial 29,[12, 168, 162],⟨areaIndex (2,3,4),true,(394557/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(394557/1000000)⟩, ⟨areaIndex (1,2,8),true,(311399/1000000)⟩, ⟨areaIndex (1,2,4),true,(178803/500000)⟩,
   ⟨areaIndex (0,3,9),true,(155153/500000)⟩, ⟨areaIndex (1,3,5),true,(694931/1000000)⟩, ⟨areaIndex (1,4,8),true,(148297/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(62153/500000)⟩, ⟨areaIndex (2,3,8),false,(121941/250000)⟩, ⟨areaIndex (1,2,8),false,(314319/500000)⟩,
   ⟨areaIndex (0,8,9),false,(626581/1000000)⟩, ⟨areaIndex (3,4,7),false,(13063/25000)⟩, ⟨areaIndex (1,3,8),false,(113517/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 23,[170, 167, 15],⟨areaIndex (2,4,5),true,(78421/250000)⟩⟩, .regular ⟨.polynomial 24,[170, 15, 154],⟨areaIndex (2,4,9),true,(363137/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[144, 0, 187, 183, 148],⟨areaIndex (0,2,9),true,(27773/250000)⟩⟩, .regular ⟨.polynomial 10,[158, 145, 177, 188, 8, 187, 12],⟨areaIndex (1,4,7),true,(34811/250000)⟩⟩,
   .regular ⟨.polynomial 30,[177, 178, 165, 20, 26, 182, 11],⟨areaIndex (1,5,7),true,(6557/31250)⟩⟩, .regular ⟨.polynomial 27,[9, 174, 166, 7, 182, 4, 22],⟨areaIndex (1,5,8),true,(67531/250000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 175, 180, 5, 0, 176, 156],⟨areaIndex (5,7,8),true,(95127/1000000)⟩⟩, .regular ⟨.polynomial 32,[174, 172, 0],⟨areaIndex (2,5,8),true,(281127/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7],⟨areaIndex (2,4,9),false,(171579/250000)⟩⟩, .support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [10, 20] ⟨areaIndex (1,2,3),true,(138627/1000000)⟩,
   .regular ⟨.polynomial 20,[10],⟨areaIndex (2,4,5),false,(605443/1000000)⟩⟩, .regular ⟨.polynomial 20,[10],⟨areaIndex (2,3,4),false,(171579/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(171579/250000)⟩, ⟨areaIndex (2,4,5),false,(605443/1000000)⟩, ⟨areaIndex (1,2,3),true,(138627/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(171579/250000)⟩, ⟨areaIndex (2,5,8),true,(281127/1000000)⟩, ⟨areaIndex (5,7,8),true,(95127/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(67531/250000)⟩, ⟨areaIndex (1,5,7),true,(6557/31250)⟩, ⟨areaIndex (1,4,7),true,(34811/250000)⟩,
   ⟨areaIndex (0,2,9),true,(27773/250000)⟩, ⟨areaIndex (2,4,9),true,(363137/1000000)⟩, ⟨areaIndex (2,4,5),true,(78421/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[21, 164, 196, 142, 203, 13, 193],⟨areaIndex (1,2,7),true,(25083/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[21, 178, 187, 0, 152, 12, 170],⟨areaIndex (4,5,7),true,(63847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[162, 177, 19, 191, 195, 186, 12],⟨areaIndex (2,8,9),true,(7091/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[162, 176, 9, 192, 5, 188],⟨areaIndex (2,3,8),true,(26071/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[140, 177, 8, 0, 6, 163],⟨areaIndex (1,3,8),false,(567523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[6, 3, 184, 187, 5, 140],⟨areaIndex (3,4,7),false,(20899/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[9, 171, 3, 187, 15, 169],⟨areaIndex (0,8,9),false,(156639/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[10, 172, 4, 188, 169, 168],⟨areaIndex (1,2,8),false,(157157/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[11, 173, 5, 189, 8, 192],⟨areaIndex (2,3,8),false,(243857/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[3, 176, 180, 184, 201, 17],⟨areaIndex (1,4,8),true,(37079/250000)⟩⟩,
   .regular ⟨.polynomial 33,[196, 15],⟨areaIndex (1,3,5),true,(694977/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 19, 193],⟨areaIndex (1,2,4),true,(357659/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(357659/1000000)⟩, ⟨areaIndex (1,3,5),true,(694977/1000000)⟩, ⟨areaIndex (1,4,8),true,(37079/250000)⟩,
   ⟨areaIndex (2,3,8),false,(243857/500000)⟩, ⟨areaIndex (1,2,8),false,(157157/250000)⟩, ⟨areaIndex (0,8,9),false,(156639/250000)⟩,
   ⟨areaIndex (3,4,7),false,(20899/40000)⟩, ⟨areaIndex (1,3,8),false,(567523/1000000)⟩, ⟨areaIndex (2,3,8),true,(26071/125000)⟩,
   ⟨areaIndex (2,8,9),true,(7091/40000)⟩, ⟨areaIndex (4,5,7),true,(63847/500000)⟩, ⟨areaIndex (1,2,7),true,(25083/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 22,[11, 198, 189],⟨areaIndex (1,2,8),true,(62283/200000)⟩⟩, .regular ⟨.polynomial 29,[9, 194, 188],⟨areaIndex (2,3,4),true,(49321/125000)⟩⟩,
   .regular ⟨.polynomial 23,[196, 193, 12],⟨areaIndex (2,4,5),true,(156847/500000)⟩⟩, .regular ⟨.polynomial 24,[196, 12, 180],⟨areaIndex (2,4,9),true,(14531/40000)⟩⟩,
   .regular ⟨.polynomial 7,[170, 0, 213, 209, 174],⟨areaIndex (0,2,9),true,(55553/500000)⟩⟩, .regular ⟨.polynomial 10,[184, 171, 203, 214, 7, 213, 10],⟨areaIndex (1,4,7),true,(139253/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[203, 204, 191, 17, 22, 208, 9],⟨areaIndex (1,5,7),true,(209857/1000000)⟩⟩, .regular ⟨.polynomial 27,[8, 200, 192, 7, 208, 4, 19],⟨areaIndex (1,5,8),true,(3377/12500)⟩⟩,
   .regular ⟨.polynomial 31,[1, 201, 206, 5, 0, 202, 182],⟨areaIndex (5,7,8),true,(95137/1000000)⟩⟩, .regular ⟨.polynomial 32,[200, 198, 0],⟨areaIndex (2,5,8),true,(281137/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7],⟨areaIndex (2,4,9),false,(343153/500000)⟩⟩, .support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [10, 18] ⟨areaIndex (1,2,3),true,(138653/1000000)⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(138653/1000000)⟩, ⟨areaIndex (2,4,9),false,(343153/500000)⟩, ⟨areaIndex (2,5,8),true,(281137/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(95137/1000000)⟩, ⟨areaIndex (1,5,8),true,(3377/12500)⟩, ⟨areaIndex (1,5,7),true,(209857/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(139253/1000000)⟩, ⟨areaIndex (0,2,9),true,(55553/500000)⟩, ⟨areaIndex (2,4,9),true,(14531/40000)⟩,
   ⟨areaIndex (2,4,5),true,(156847/500000)⟩, ⟨areaIndex (2,3,4),true,(49321/125000)⟩, ⟨areaIndex (1,2,8),true,(62283/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 20,[10],⟨areaIndex (2,4,5),false,(75679/125000)⟩⟩, .regular ⟨.polynomial 20,[10],⟨areaIndex (2,3,4),false,(343153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[19, 190, 222, 168, 229, 13, 219],⟨areaIndex (1,2,7),true,(125419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[19, 204, 213, 0, 178, 12, 196],⟨areaIndex (4,5,7),true,(7981/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[188, 203, 18, 217, 221, 212, 12],⟨areaIndex (2,8,9),true,(88659/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[188, 202, 9, 218, 5, 214],⟨areaIndex (2,3,8),true,(20857/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[166, 203, 8, 0, 6, 189],⟨areaIndex (1,3,8),false,(567509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[6, 3, 210, 213, 5, 166],⟨areaIndex (3,4,7),false,(104493/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[9, 197, 3, 213, 15, 195],⟨areaIndex (0,8,9),false,(12531/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[10, 198, 4, 214, 195, 194],⟨areaIndex (1,2,8),false,(314313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[11, 199, 5, 215, 8, 218],⟨areaIndex (2,3,8),false,(60963/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[3, 202, 206, 210, 227, 17],⟨areaIndex (1,4,8),true,(927/6250)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(927/6250)⟩, ⟨areaIndex (2,3,8),false,(60963/125000)⟩, ⟨areaIndex (1,2,8),false,(314313/500000)⟩,
   ⟨areaIndex (0,8,9),false,(12531/20000)⟩, ⟨areaIndex (3,4,7),false,(104493/200000)⟩, ⟨areaIndex (1,3,8),false,(567509/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(20857/100000)⟩, ⟨areaIndex (2,8,9),true,(88659/500000)⟩, ⟨areaIndex (4,5,7),true,(7981/62500)⟩,
   ⟨areaIndex (1,2,7),true,(125419/1000000)⟩, ⟨areaIndex (2,3,4),false,(343153/500000)⟩, ⟨areaIndex (2,4,5),false,(75679/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 33,[222, 15],⟨areaIndex (1,3,5),true,(694987/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 19, 219],⟨areaIndex (1,2,4),true,(44709/125000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 224, 215],⟨areaIndex (1,2,8),true,(311419/1000000)⟩⟩, .regular ⟨.polynomial 29,[9, 220, 214],⟨areaIndex (2,3,4),true,(39457/100000)⟩⟩,
   .regular ⟨.polynomial 23,[222, 219, 12],⟨areaIndex (2,4,5),true,(9803/31250)⟩⟩, .regular ⟨.polynomial 24,[222, 12, 206],⟨areaIndex (2,4,9),true,(181659/500000)⟩⟩,
   .regular ⟨.polynomial 7,[196, 0, 239, 235, 200],⟨areaIndex (0,2,9),true,(111111/1000000)⟩⟩, .regular ⟨.polynomial 10,[210, 197, 229, 240, 7, 239, 10],⟨areaIndex (1,4,7),true,(69627/500000)⟩⟩,
   .regular ⟨.polynomial 30,[229, 230, 217, 17, 22, 234, 9],⟨areaIndex (1,5,7),true,(26233/125000)⟩⟩, .regular ⟨.polynomial 27,[8, 226, 218, 7, 234, 4, 19],⟨areaIndex (1,5,8),true,(33771/125000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 227, 232, 5, 0, 228, 208],⟨areaIndex (5,7,8),true,(95139/1000000)⟩⟩, .regular ⟨.polynomial 32,[226, 224, 0],⟨areaIndex (2,5,8),true,(281139/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(281139/1000000)⟩, ⟨areaIndex (5,7,8),true,(95139/1000000)⟩, ⟨areaIndex (1,5,8),true,(33771/125000)⟩,
   ⟨areaIndex (1,5,7),true,(26233/125000)⟩, ⟨areaIndex (1,4,7),true,(69627/500000)⟩, ⟨areaIndex (0,2,9),true,(111111/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(181659/500000)⟩, ⟨areaIndex (2,4,5),true,(9803/31250)⟩, ⟨areaIndex (2,3,4),true,(39457/100000)⟩,
   ⟨areaIndex (1,2,8),true,(311419/1000000)⟩, ⟨areaIndex (1,2,4),true,(44709/125000)⟩, ⟨areaIndex (1,3,5),true,(694987/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 18,[7],⟨areaIndex (2,4,9),false,(21447/31250)⟩⟩, .support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [10, 18] ⟨areaIndex (1,2,3),true,(138659/1000000)⟩,
   .regular ⟨.polynomial 20,[10],⟨areaIndex (2,4,5),false,(60543/100000)⟩⟩, .regular ⟨.polynomial 20,[10],⟨areaIndex (2,3,4),false,(21447/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[19, 216, 248, 194, 255, 13, 245],⟨areaIndex (1,2,7),true,(6271/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[19, 230, 239, 0, 204, 12, 222],⟨areaIndex (4,5,7),true,(127697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[214, 229, 18, 243, 247, 238, 12],⟨areaIndex (2,8,9),true,(44333/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[214, 228, 9, 244, 5, 240],⟨areaIndex (2,3,8),true,(208571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[5, 2, 235, 238, 4, 191],⟨areaIndex (3,4,7),false,(522463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[8, 222, 2, 238, 14, 220],⟨areaIndex (0,8,9),false,(626549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 225, 229, 233, 250, 14],⟨areaIndex (1,4,8),true,(148321/1000000)⟩⟩, .regular ⟨.polynomial 33,[245, 12],⟨areaIndex (1,3,5),true,(694989/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(694989/1000000)⟩, ⟨areaIndex (1,4,8),true,(148321/1000000)⟩, ⟨areaIndex (0,8,9),false,(626549/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(522463/1000000)⟩, ⟨areaIndex (2,3,8),true,(208571/1000000)⟩, ⟨areaIndex (2,8,9),true,(44333/250000)⟩,
   ⟨areaIndex (4,5,7),true,(127697/1000000)⟩, ⟨areaIndex (1,2,7),true,(6271/50000)⟩, ⟨areaIndex (2,3,4),false,(21447/31250)⟩,
   ⟨areaIndex (2,4,5),false,(60543/100000)⟩, ⟨areaIndex (1,2,3),true,(138659/1000000)⟩, ⟨areaIndex (2,4,9),false,(21447/31250)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 29,[4, 241, 235],⟨areaIndex (2,3,4),true,(394571/1000000)⟩⟩, .regular ⟨.polynomial 23,[243, 240, 7],⟨areaIndex (2,4,5),true,(313697/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[243, 7, 227],⟨areaIndex (2,4,9),true,(90833/250000)⟩⟩, .regular ⟨.polynomial 10,[230, 217, 249, 260, 4, 259, 5],⟨areaIndex (1,4,7),true,(27851/200000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 0, 246],⟨areaIndex (1,2,4),true,(14307/40000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (2,4,9),false,(686303/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(605429/1000000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,3,4),false,(686303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[228, 243, 9, 257, 261, 252, 5],⟨areaIndex (2,8,9),true,(22167/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[2, 15, 248, 251, 1, 204],⟨areaIndex (3,4,7),false,(261231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[4, 235, 1, 251, 2, 254],⟨areaIndex (2,3,8),false,(487701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 238, 242, 246, 263, 7],⟨areaIndex (1,4,8),true,(74161/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(74161/500000)⟩, ⟨areaIndex (2,3,8),false,(487701/1000000)⟩, ⟨areaIndex (3,4,7),false,(261231/500000)⟩,
   ⟨areaIndex (2,8,9),true,(22167/125000)⟩, ⟨areaIndex (2,3,4),false,(686303/1000000)⟩, ⟨areaIndex (2,4,5),false,(605429/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(686303/1000000)⟩, ⟨areaIndex (1,2,4),true,(14307/40000)⟩, ⟨areaIndex (1,4,7),true,(27851/200000)⟩,
   ⟨areaIndex (2,4,9),true,(90833/250000)⟩, ⟨areaIndex (2,4,5),true,(313697/1000000)⟩, ⟨areaIndex (2,3,4),true,(394571/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 30,[257, 258, 245, 19, 24, 262, 1],⟨areaIndex (1,5,7),true,(104933/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(104933/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(155153/500000)⟩, ⟨areaIndex (1,2,4),true,(14307/40000)⟩, ⟨areaIndex (1,3,5),true,(694989/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(74161/500000)⟩, ⟨areaIndex (1,5,7),true,(104933/500000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmppmStage0
