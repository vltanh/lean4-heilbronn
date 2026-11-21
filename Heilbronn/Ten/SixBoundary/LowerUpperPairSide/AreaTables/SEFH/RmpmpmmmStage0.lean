module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((249829/1000000),(907/1000)), ((119863/1000000),(807987/1000000)), ((21133/200000),(645551/1000000)), ((277727/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩,
   ⟨areaIndex (2,4,9),false,(157292265657/200000000000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(5907279113/40000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (157292265657/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (5907279113/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 3 0 2 4 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 2 4 5 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 4 0 1 3 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 3 5 1 4 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 5 2 4 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 5 2 4 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,1,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,2,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,3,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (1,4,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (2,3,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (2,4,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,4,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,1,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,2,3) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,4,9) 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (3,4,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 1 5 0 2 3 4

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 7 0 1 3 4

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 2 7 1 3 4 5

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 3 8 0 2 4 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (0,3,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 4 8 0 2 3 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((1),[(0,2,3),(0,2,5)]), ((-110889/40000),[(0,2,3)]), ((110889/40000),[(2,3,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 3)
        (c := 4) (d := 5) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((833/1000) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (833/1000)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation43 : Relation := .six 5 8 0 2 3 4

def clause43 : Clause := [(relation43.index facts false).getD []]

def terms44 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .fan (4,5,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 7 9 2 3 5 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (3,5,7,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (1,3,4) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 4 3 5 8 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 7 9 0 2 3 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,3,7,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (4,5,8,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 27, 21],⟨areaIndex (2,4,7),false,(683539/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 25, 21],⟨areaIndex (2,3,8),false,(683539/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[38, 28, 37, 31, 5],⟨areaIndex (1,2,3),true,(93063/1000000)⟩⟩, .regular ⟨.polynomial 3,[32, 19, 30, 23, 1],⟨areaIndex (3,4,7),true,(26769/250000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 26, 43, 33, 11],⟨areaIndex (2,4,5),true,(3893/31250)⟩⟩, .regular ⟨.polynomial 5,[34, 16, 29, 1, 4],⟨areaIndex (3,4,8),true,(108991/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 38, 31, 52, 44, 3, 12],⟨areaIndex (0,2,7),true,(131431/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 39, 20, 4, 32, 40, 13],⟨areaIndex (2,5,7),true,(85879/500000)⟩⟩,
   .regular ⟨.polynomial 8,[54, 33, 40, 51, 48, 44, 13],⟨areaIndex (0,1,7),true,(115261/1000000)⟩⟩, .regular ⟨.polynomial 9,[40, 27, 20, 42, 39, 28, 11],⟨areaIndex (1,7,8),true,(125473/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[35, 28, 21, 38, 34, 29, 12],⟨areaIndex (2,7,8),true,(125473/1000000)⟩⟩, .regular ⟨.polynomial 11,[35, 28, 21, 39, 34, 29, 13],⟨areaIndex (2,8,9),true,(155091/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(155091/1000000)⟩, ⟨areaIndex (2,7,8),true,(125473/1000000)⟩, ⟨areaIndex (1,7,8),true,(125473/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(115261/1000000)⟩, ⟨areaIndex (2,5,7),true,(85879/500000)⟩, ⟨areaIndex (0,2,7),true,(131431/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(108991/1000000)⟩, ⟨areaIndex (2,4,5),true,(3893/31250)⟩, ⟨areaIndex (3,4,7),true,(26769/250000)⟩,
   ⟨areaIndex (1,2,3),true,(93063/1000000)⟩, ⟨areaIndex (2,3,8),false,(683539/1000000)⟩, ⟨areaIndex (2,4,7),false,(683539/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[3, 52, 44],⟨areaIndex (0,1,3),true,(301261/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 53, 40],⟨areaIndex (0,2,3),true,(317431/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[20, 44, 8],⟨areaIndex (1,3,8),false,(346157/500000)⟩⟩, .regular ⟨.polynomial 15,[47, 5, 31],⟨areaIndex (1,3,8),true,(311473/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[46, 6, 27],⟨areaIndex (1,4,7),true,(311473/1000000)⟩⟩, .regular ⟨.polynomial 17,[44, 6, 33],⟨areaIndex (2,3,8),true,(311473/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[42, 7, 29],⟨areaIndex (2,4,7),true,(311473/1000000)⟩⟩, .regular ⟨.polynomial 19,[43, 7, 29],⟨areaIndex (2,4,9),true,(341091/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 38, 32],⟨areaIndex (3,4,5),true,(294991/1000000)⟩⟩, .regular ⟨.polynomial 21,[18],⟨areaIndex (1,2,5),true,(93063/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[1],⟨areaIndex (2,3,5),false,(705009/1000000)⟩⟩, .regular ⟨.polynomial 23,[52],⟨areaIndex (2,4,5),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(705009/1000000)⟩, ⟨areaIndex (1,2,5),true,(93063/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(294991/1000000)⟩, ⟨areaIndex (2,4,9),true,(341091/1000000)⟩, ⟨areaIndex (2,4,7),true,(311473/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(311473/1000000)⟩, ⟨areaIndex (1,4,7),true,(311473/1000000)⟩, ⟨areaIndex (1,3,8),true,(311473/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(346157/500000)⟩, ⟨areaIndex (0,2,3),true,(317431/1000000)⟩, ⟨areaIndex (0,1,3),true,(301261/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[30, 18, 54, 8, 59, 50, 4],⟨areaIndex (2,8,9),true,(89703/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,3,4, false⟩,[10, 41, 15, 57, 59, 19],⟨areaIndex (3,4,7),true,(107867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[31, 0, 7, 53, 73, 13, 71],⟨areaIndex (0,1,7),true,(168957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[4, 46, 19, 54, 32, 22],⟨areaIndex (2,4,7),false,(623699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[5, 47, 20, 55, 57, 7],⟨areaIndex (3,4,7),true,(6523/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[1, 40, 18, 53, 58, 0],⟨areaIndex (3,4,8),true,(24587/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,3,9, false⟩,[33, 40, 5, 54, 34, 31],⟨areaIndex (3,8,9),false,(294161/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[33, 43, 49, 1, 17, 74, 73],⟨areaIndex (0,2,8),true,(27489/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[32, 41, 47, 51, 29, 10, 67],⟨areaIndex (1,2,7),true,(46507/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[2, 41, 48, 49, 19, 1, 74],⟨areaIndex (0,2,7),true,(135503/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 74, 66],⟨areaIndex (0,1,3),true,(354957/1000000)⟩⟩, .regular ⟨.polynomial 25,[1, 75, 62],⟨areaIndex (0,2,3),true,(321503/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(321503/1000000)⟩, ⟨areaIndex (0,1,3),true,(354957/1000000)⟩, ⟨areaIndex (0,2,7),true,(135503/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(46507/500000)⟩, ⟨areaIndex (0,2,8),true,(27489/200000)⟩, ⟨areaIndex (3,8,9),false,(294161/500000)⟩,
   ⟨areaIndex (3,4,8),true,(24587/200000)⟩, ⟨areaIndex (3,4,7),true,(6523/50000)⟩, ⟨areaIndex (2,4,7),false,(623699/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(168957/1000000)⟩, ⟨areaIndex (3,4,7),true,(107867/1000000)⟩, ⟨areaIndex (2,8,9),true,(89703/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 26,[60, 11, 46],⟨areaIndex (2,4,9),true,(182703/500000)⟩⟩, .regular ⟨.polynomial 27,[7, 55, 49],⟨areaIndex (3,4,5),true,(61787/200000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 33, 80, 67, 15],⟨areaIndex (0,2,4),true,(148357/1000000)⟩⟩, .regular ⟨.polynomial 29,[36, 34, 17, 68, 16],⟨areaIndex (1,2,4),true,(54027/500000)⟩⟩,
   .regular ⟨.polynomial 2,[0, 66, 75, 69, 43],⟨areaIndex (1,2,3),true,(94843/1000000)⟩⟩, .regular ⟨.polynomial 30,[47, 18, 0, 3, 70],⟨areaIndex (1,3,5),false,(27071/31250)⟩⟩,
   .regular ⟨.polynomial 31,[71, 61, 69, 4, 19],⟨areaIndex (3,4,7),true,(1323/10000)⟩⟩, .regular ⟨.polynomial 32,[88, 5, 82, 77, 50],⟨areaIndex (1,4,5),true,(114503/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 6, 83, 73, 20],⟨areaIndex (0,3,4),true,(360701/1000000)⟩⟩, .regular ⟨.polynomial 4,[6, 7, 84, 74, 52],⟨areaIndex (2,4,5),true,(130029/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[75, 57, 70, 3, 18],⟨areaIndex (3,4,8),true,(123209/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 3, 76, 91, 2, 25, 5],⟨areaIndex (0,2,4),true,(155751/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(155751/1000000)⟩, ⟨areaIndex (3,4,8),true,(123209/1000000)⟩, ⟨areaIndex (2,4,5),true,(130029/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(360701/1000000)⟩, ⟨areaIndex (1,4,5),true,(114503/1000000)⟩, ⟨areaIndex (3,4,7),true,(1323/10000)⟩,
   ⟨areaIndex (1,3,5),false,(27071/31250)⟩, ⟨areaIndex (1,2,3),true,(94843/1000000)⟩, ⟨areaIndex (1,2,4),true,(54027/500000)⟩,
   ⟨areaIndex (0,2,4),true,(148357/1000000)⟩, ⟨areaIndex (3,4,5),true,(61787/200000)⟩, ⟨areaIndex (2,4,9),true,(182703/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 34,[13, 29, 3, 15, 93, 75, 54],⟨areaIndex (0,2,7),true,(43033/250000)⟩⟩, .regular ⟨.polynomial 35,[11, 16, 5, 76, 82, 30, 55],⟨areaIndex (2,5,7),true,(188913/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[33, 68, 61, 83, 80, 69, 52],⟨areaIndex (1,7,8),true,(32661/250000)⟩⟩, .regular ⟨.polynomial 10,[32, 69, 62, 79, 75, 70, 53],⟨areaIndex (2,7,8),true,(32661/250000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 70, 91, 34, 94, 5, 28],⟨areaIndex (0,3,8),true,(35889/200000)⟩⟩, .regular ⟨.polynomial 13,[4, 93, 80],⟨areaIndex (0,2,3),true,(89533/250000)⟩⟩,
   .regular ⟨.polynomial 15,[86, 3, 70],⟨areaIndex (1,3,8),true,(79161/250000)⟩⟩, .regular ⟨.polynomial 16,[85, 4, 66],⟨areaIndex (1,4,7),true,(79161/250000)⟩⟩,
   .regular ⟨.polynomial 17,[83, 4, 72],⟨areaIndex (2,3,8),true,(79161/250000)⟩⟩, .regular ⟨.polynomial 18,[81, 5, 68],⟨areaIndex (2,4,7),true,(79161/250000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 76, 70],⟨areaIndex (3,4,5),true,(309209/1000000)⟩⟩, .regular ⟨.polynomial 21,[18],⟨areaIndex (1,2,5),true,(94843/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(94843/1000000)⟩, ⟨areaIndex (3,4,5),true,(309209/1000000)⟩, ⟨areaIndex (2,4,7),true,(79161/250000)⟩,
   ⟨areaIndex (2,3,8),true,(79161/250000)⟩, ⟨areaIndex (1,4,7),true,(79161/250000)⟩, ⟨areaIndex (1,3,8),true,(79161/250000)⟩,
   ⟨areaIndex (0,2,3),true,(89533/250000)⟩, ⟨areaIndex (0,3,8),true,(35889/200000)⟩, ⟨areaIndex (2,7,8),true,(32661/250000)⟩,
   ⟨areaIndex (1,7,8),true,(32661/250000)⟩, ⟨areaIndex (2,5,7),true,(188913/1000000)⟩, ⟨areaIndex (0,2,7),true,(43033/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 22,[1],⟨areaIndex (2,3,5),false,(690791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[67, 14, 91, 6, 96, 87, 24],⟨areaIndex (2,8,9),true,(3789/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[67, 19, 4, 89, 109, 27, 107],⟨areaIndex (0,1,7),true,(189749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[2, 82, 13, 90, 68, 17],⟨areaIndex (2,4,7),false,(123581/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[3, 83, 14, 91, 93, 5],⟨areaIndex (3,4,7),true,(6753/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[1, 76, 13, 89, 94, 0],⟨areaIndex (3,4,8),true,(6239/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[68, 78, 84, 0, 25, 26, 6],⟨areaIndex (1,2,8),true,(48473/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[36, 75, 82, 83, 26, 0, 102],⟨areaIndex (1,2,7),true,(18783/200000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 108, 100],⟨areaIndex (0,1,3),true,(375749/1000000)⟩⟩, .regular ⟨.polynomial 37,[16, 106, 3],⟨areaIndex (0,3,4),true,(15889/40000)⟩⟩,
   .regular ⟨.polynomial 26,[94, 8, 80],⟨areaIndex (2,4,9),true,(7509/20000)⟩⟩, .regular ⟨.polynomial 27,[5, 89, 83],⟨areaIndex (3,4,5),true,(15539/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(15539/50000)⟩, ⟨areaIndex (2,4,9),true,(7509/20000)⟩, ⟨areaIndex (0,3,4),true,(15889/40000)⟩,
   ⟨areaIndex (0,1,3),true,(375749/1000000)⟩, ⟨areaIndex (1,2,7),true,(18783/200000)⟩, ⟨areaIndex (1,2,8),true,(48473/500000)⟩,
   ⟨areaIndex (3,4,8),true,(6239/50000)⟩, ⟨areaIndex (3,4,7),true,(6753/50000)⟩, ⟨areaIndex (2,4,7),false,(123581/200000)⟩,
   ⟨areaIndex (0,1,7),true,(189749/1000000)⟩, ⟨areaIndex (2,8,9),true,(3789/20000)⟩, ⟨areaIndex (2,3,5),false,(690791/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 38,[3, 28, 116, 106, 30],⟨areaIndex (0,1,4),true,(124171/1000000)⟩⟩, .regular ⟨.polynomial 28,[19, 27, 115, 102, 12],⟨areaIndex (0,2,4),true,(160843/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[33, 28, 14, 103, 13],⟨areaIndex (1,2,4),true,(7071/62500)⟩⟩, .regular ⟨.polynomial 2,[0, 101, 110, 104, 78],⟨areaIndex (1,2,3),true,(23861/250000)⟩⟩,
   .regular ⟨.polynomial 39,[83, 15, 22, 4, 105],⟨areaIndex (0,3,5),false,(684541/1000000)⟩⟩, .regular ⟨.polynomial 30,[83, 16, 1, 5, 106],⟨areaIndex (1,3,5),false,(84743/100000)⟩⟩,
   .regular ⟨.polynomial 31,[107, 97, 105, 6, 17],⟨areaIndex (3,4,7),true,(135271/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 7, 118, 113, 86],⟨areaIndex (1,4,5),true,(121497/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 8, 119, 109, 87],⟨areaIndex (2,4,5),true,(134923/1000000)⟩⟩, .regular ⟨.polynomial 5,[110, 92, 105, 2, 17],⟨areaIndex (3,4,8),true,(31203/250000)⟩⟩,
   .regular ⟨.polynomial 40,[124, 10, 121, 110, 58],⟨areaIndex (0,3,5),true,(220873/1000000)⟩⟩, .regular ⟨.polynomial 40,[6, 59, 122, 111, 11],⟨areaIndex (0,2,5),false,(549537/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,5),false,(549537/1000000)⟩, ⟨areaIndex (0,3,5),true,(220873/1000000)⟩, ⟨areaIndex (3,4,8),true,(31203/250000)⟩,
   ⟨areaIndex (2,4,5),true,(134923/1000000)⟩, ⟨areaIndex (1,4,5),true,(121497/1000000)⟩, ⟨areaIndex (3,4,7),true,(135271/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(84743/100000)⟩, ⟨areaIndex (0,3,5),false,(684541/1000000)⟩, ⟨areaIndex (1,2,3),true,(23861/250000)⟩,
   ⟨areaIndex (1,2,4),true,(7071/62500)⟩, ⟨areaIndex (0,2,4),true,(160843/1000000)⟩, ⟨areaIndex (0,1,4),true,(124171/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 33,[30, 4, 113, 128, 14, 24, 6],⟨areaIndex (0,2,4),true,(42991/250000)⟩⟩, .regular ⟨.polynomial 34,[16, 27, 15, 17, 12, 112, 91],⟨areaIndex (0,2,7),true,(187667/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 18, 6, 113, 119, 28, 92],⟨areaIndex (2,5,7),true,(3851/20000)⟩⟩, .regular ⟨.polynomial 9,[31, 105, 98, 120, 117, 106, 89],⟨areaIndex (1,7,8),true,(131467/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[30, 106, 99, 116, 112, 107, 90],⟨areaIndex (2,7,8),true,(131467/1000000)⟩⟩, .regular ⟨.polynomial 36,[4, 107, 128, 32, 131, 7, 65],⟨areaIndex (0,3,8),true,(186431/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[36, 102, 7, 114, 132, 8, 29],⟨areaIndex (0,4,8),true,(94753/1000000)⟩⟩, .regular ⟨.polynomial 13,[5, 131, 118],⟨areaIndex (0,2,3),true,(373667/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[124, 4, 108],⟨areaIndex (1,3,8),true,(317467/1000000)⟩⟩, .regular ⟨.polynomial 16,[123, 5, 104],⟨areaIndex (1,4,7),true,(317467/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[121, 5, 110],⟨areaIndex (2,3,8),true,(317467/1000000)⟩⟩, .regular ⟨.polynomial 18,[119, 6, 106],⟨areaIndex (2,4,7),true,(317467/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(317467/1000000)⟩, ⟨areaIndex (2,3,8),true,(317467/1000000)⟩, ⟨areaIndex (1,4,7),true,(317467/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(317467/1000000)⟩, ⟨areaIndex (0,2,3),true,(373667/1000000)⟩, ⟨areaIndex (0,4,8),true,(94753/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(186431/1000000)⟩, ⟨areaIndex (2,7,8),true,(131467/1000000)⟩, ⟨areaIndex (1,7,8),true,(131467/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(3851/20000)⟩, ⟨areaIndex (0,2,7),true,(187667/1000000)⟩, ⟨areaIndex (0,2,4),true,(42991/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 20,[14, 114, 108],⟨areaIndex (3,4,5),true,(77703/250000)⟩⟩, .regular ⟨.polynomial 21,[21],⟨areaIndex (1,2,5),true,(23861/250000)⟩⟩,
   .regular ⟨.polynomial 22,[1],⟨areaIndex (2,3,5),false,(172297/250000)⟩⟩, .regular ⟨.polynomial 23,[18],⟨areaIndex (2,3,4),false,(865077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[106, 18, 130, 7, 135, 126, 29],⟨areaIndex (2,8,9),true,(96633/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[1, 22, 5, 128, 148, 32, 28],⟨areaIndex (0,1,7),true,(100057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[2, 20, 126, 7, 144, 19, 141],⟨areaIndex (0,5,8),true,(53373/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[4, 122, 16, 130, 3, 22],⟨areaIndex (2,4,7),false,(613401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[5, 123, 17, 131, 133, 7],⟨areaIndex (3,4,7),true,(13559/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[1, 116, 16, 129, 134, 0],⟨areaIndex (3,4,8),true,(125777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[108, 118, 124, 0, 30, 31, 8],⟨areaIndex (1,2,8),true,(98261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[76, 115, 122, 123, 31, 0, 142],⟨areaIndex (1,2,7),true,(94217/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(94217/1000000)⟩, ⟨areaIndex (1,2,8),true,(98261/1000000)⟩, ⟨areaIndex (3,4,8),true,(125777/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(13559/100000)⟩, ⟨areaIndex (2,4,7),false,(613401/1000000)⟩, ⟨areaIndex (0,5,8),true,(53373/500000)⟩,
   ⟨areaIndex (0,1,7),true,(100057/500000)⟩, ⟨areaIndex (2,8,9),true,(96633/500000)⟩, ⟨areaIndex (2,3,4),false,(865077/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(172297/250000)⟩, ⟨areaIndex (1,2,5),true,(23861/250000)⟩, ⟨areaIndex (3,4,5),true,(77703/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.support 42 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [9, 24] ⟨areaIndex (0,2,3),false,(859583/1000000)⟩, .regular ⟨.polynomial 24,[7, 149, 141],⟨areaIndex (0,1,3),true,(193057/500000)⟩⟩,
   .regular ⟨.polynomial 37,[20, 19, 4],⟨areaIndex (0,3,4),true,(406961/1000000)⟩⟩, .regular ⟨.polynomial 26,[135, 10, 121],⟨areaIndex (2,4,9),true,(189633/500000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 130, 124],⟨areaIndex (3,4,5),true,(311777/1000000)⟩⟩, .regular ⟨.polynomial 38,[3, 33, 157, 147, 35],⟨areaIndex (0,1,4),true,(131519/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[38, 33, 16, 143, 15],⟨areaIndex (1,2,4),true,(22959/200000)⟩⟩, .regular ⟨.polynomial 2,[0, 141, 150, 144, 118],⟨areaIndex (1,2,3),true,(2391/25000)⟩⟩,
   .regular ⟨.polynomial 39,[123, 17, 24, 3, 145],⟨areaIndex (0,3,5),false,(675087/1000000)⟩⟩, .regular ⟨.polynomial 30,[123, 18, 1, 4, 146],⟨areaIndex (1,3,5),false,(845139/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[147, 137, 145, 5, 19],⟨areaIndex (3,4,7),true,(3393/25000)⟩⟩, .regular ⟨.polynomial 32,[5, 6, 158, 153, 126],⟨areaIndex (1,4,5),true,(62171/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(62171/500000)⟩, ⟨areaIndex (3,4,7),true,(3393/25000)⟩, ⟨areaIndex (1,3,5),false,(845139/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(675087/1000000)⟩, ⟨areaIndex (1,2,3),true,(2391/25000)⟩, ⟨areaIndex (1,2,4),true,(22959/200000)⟩,
   ⟨areaIndex (0,1,4),true,(131519/1000000)⟩, ⟨areaIndex (3,4,5),true,(311777/1000000)⟩, ⟨areaIndex (2,4,9),true,(189633/500000)⟩,
   ⟨areaIndex (0,3,4),true,(406961/1000000)⟩, ⟨areaIndex (0,1,3),true,(193057/500000)⟩, ⟨areaIndex (0,2,3),false,(859583/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 4,[35, 7, 159, 149, 127],⟨areaIndex (2,4,5),true,(139197/1000000)⟩⟩, .regular ⟨.polynomial 5,[150, 132, 145, 2, 17],⟨areaIndex (3,4,8),true,(31449/250000)⟩⟩,
   .regular ⟨.polynomial 40,[164, 9, 161, 150, 98],⟨areaIndex (0,3,5),true,(27647/125000)⟩⟩, .regular ⟨.polynomial 40,[6, 99, 162, 151, 10],⟨areaIndex (0,2,5),false,(1077/2000)⟩⟩,
   .regular ⟨.polynomial 33,[32, 4, 153, 168, 13, 26, 6],⟨areaIndex (0,2,4),true,(177303/1000000)⟩⟩, .regular ⟨.polynomial 34,[15, 29, 14, 17, 11, 152, 131],⟨areaIndex (0,2,7),true,(12101/62500)⟩⟩,
   .regular ⟨.polynomial 35,[13, 18, 6, 153, 159, 30, 132],⟨areaIndex (2,5,7),true,(193439/1000000)⟩⟩, .regular ⟨.polynomial 9,[33, 145, 138, 160, 157, 146, 129],⟨areaIndex (1,7,8),true,(65799/500000)⟩⟩,
   .regular ⟨.polynomial 10,[32, 146, 139, 156, 152, 147, 130],⟨areaIndex (2,7,8),true,(65799/500000)⟩⟩, .regular ⟨.polynomial 36,[4, 147, 168, 34, 171, 7, 105],⟨areaIndex (0,3,8),true,(188603/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[38, 142, 7, 154, 172, 8, 31],⟨areaIndex (0,4,8),true,(24311/250000)⟩⟩, .regular ⟨.polynomial 43,[39, 143, 160, 28, 6, 149, 138],⟨areaIndex (2,5,8),true,(73819/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(73819/500000)⟩, ⟨areaIndex (0,4,8),true,(24311/250000)⟩, ⟨areaIndex (0,3,8),true,(188603/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(65799/500000)⟩, ⟨areaIndex (1,7,8),true,(65799/500000)⟩, ⟨areaIndex (2,5,7),true,(193439/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(12101/62500)⟩, ⟨areaIndex (0,2,4),true,(177303/1000000)⟩, ⟨areaIndex (0,2,5),false,(1077/2000)⟩,
   ⟨areaIndex (0,3,5),true,(27647/125000)⟩, ⟨areaIndex (3,4,8),true,(31449/250000)⟩, ⟨areaIndex (2,4,5),true,(139197/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 13,[6, 172, 159],⟨areaIndex (0,2,3),true,(11863/31250)⟩⟩, .regular ⟨.polynomial 15,[165, 5, 149],⟨areaIndex (1,3,8),true,(158799/500000)⟩⟩,
   .regular ⟨.polynomial 16,[164, 6, 145],⟨areaIndex (1,4,7),true,(158799/500000)⟩⟩, .regular ⟨.polynomial 17,[162, 6, 151],⟨areaIndex (2,3,8),true,(158799/500000)⟩⟩,
   .regular ⟨.polynomial 18,[160, 7, 147],⟨areaIndex (2,4,7),true,(158799/500000)⟩⟩, .regular ⟨.polynomial 20,[15, 155, 149],⟨areaIndex (3,4,5),true,(77949/250000)⟩⟩,
   .regular ⟨.polynomial 21,[22],⟨areaIndex (1,2,5),true,(2391/25000)⟩⟩, .regular ⟨.polynomial 22,[1],⟨areaIndex (2,3,5),false,(172051/250000)⟩⟩,
   .regular ⟨.polynomial 23,[19],⟨areaIndex (2,3,4),false,(860803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[32, 168, 181, 15, 38, 9, 159],⟨areaIndex (5,7,8),true,(50199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[148, 20, 172, 8, 177, 168, 30],⟨areaIndex (2,8,9),true,(97331/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[2, 24, 6, 170, 190, 33, 29],⟨areaIndex (0,1,7),true,(205307/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(205307/1000000)⟩, ⟨areaIndex (2,8,9),true,(97331/500000)⟩, ⟨areaIndex (5,7,8),true,(50199/500000)⟩,
   ⟨areaIndex (2,3,4),false,(860803/1000000)⟩, ⟨areaIndex (2,3,5),false,(172051/250000)⟩, ⟨areaIndex (1,2,5),true,(2391/25000)⟩,
   ⟨areaIndex (3,4,5),true,(77949/250000)⟩, ⟨areaIndex (2,4,7),true,(158799/500000)⟩, ⟨areaIndex (2,3,8),true,(158799/500000)⟩,
   ⟨areaIndex (1,4,7),true,(158799/500000)⟩, ⟨areaIndex (1,3,8),true,(158799/500000)⟩, ⟨areaIndex (0,2,3),true,(11863/31250)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[3, 22, 168, 8, 186, 21, 183],⟨areaIndex (0,5,8),true,(106847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[5, 164, 18, 172, 4, 24],⟨areaIndex (2,4,7),false,(121869/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[6, 165, 19, 173, 175, 8],⟨areaIndex (3,4,7),true,(135917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[7, 166, 20, 174, 123, 149],⟨areaIndex (4,5,7),false,(23377/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[2, 159, 19, 172, 177, 1],⟨areaIndex (3,4,8),true,(15833/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[151, 161, 167, 0, 33, 34, 10],⟨areaIndex (1,2,8),true,(9869/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[119, 158, 165, 166, 34, 0, 185],⟨areaIndex (1,2,7),true,(23579/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 9, 162, 163, 36, 12, 0],⟨areaIndex (1,2,8),true,(3093/31250)⟩⟩,
   .support 42 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [12, 28] ⟨areaIndex (0,2,3),false,(170823/200000)⟩, .regular ⟨.polynomial 24,[9, 193, 185],⟨areaIndex (0,1,3),true,(391307/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[24, 23, 5],⟨areaIndex (0,3,4),true,(412511/1000000)⟩⟩, .regular ⟨.polynomial 26,[179, 12, 165],⟨areaIndex (2,4,9),true,(190331/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(190331/500000)⟩, ⟨areaIndex (0,3,4),true,(412511/1000000)⟩, ⟨areaIndex (0,1,3),true,(391307/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(170823/200000)⟩, ⟨areaIndex (1,2,8),true,(3093/31250)⟩, ⟨areaIndex (1,2,7),true,(23579/250000)⟩,
   ⟨areaIndex (1,2,8),true,(9869/100000)⟩, ⟨areaIndex (3,4,8),true,(15833/125000)⟩, ⟨areaIndex (4,5,7),false,(23377/50000)⟩,
   ⟨areaIndex (3,4,7),true,(135917/1000000)⟩, ⟨areaIndex (2,4,7),false,(121869/200000)⟩, ⟨areaIndex (0,5,8),true,(106847/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 27,[7, 174, 168],⟨areaIndex (3,4,5),true,(39083/125000)⟩⟩, .regular ⟨.polynomial 38,[3, 37, 201, 191, 39],⟨areaIndex (0,1,4),true,(133939/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[42, 37, 19, 187, 18],⟨areaIndex (1,2,4),true,(115789/1000000)⟩⟩, .regular ⟨.polynomial 2,[0, 185, 194, 188, 162],⟨areaIndex (1,2,3),true,(47879/500000)⟩⟩,
   .regular ⟨.polynomial 39,[167, 20, 27, 3, 189],⟨areaIndex (0,3,5),false,(335363/500000)⟩⟩, .regular ⟨.polynomial 30,[167, 21, 1, 4, 190],⟨areaIndex (1,3,5),false,(168739/200000)⟩⟩,
   .regular ⟨.polynomial 31,[191, 181, 189, 5, 22],⟨areaIndex (3,4,7),true,(68017/500000)⟩⟩, .regular ⟨.polynomial 32,[5, 6, 202, 197, 170],⟨areaIndex (1,4,5),true,(12537/100000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 7, 203, 193, 171],⟨areaIndex (2,4,5),true,(141343/1000000)⟩⟩, .regular ⟨.polynomial 5,[194, 176, 189, 2, 19],⟨areaIndex (3,4,8),true,(63341/500000)⟩⟩,
   .regular ⟨.polynomial 40,[208, 9, 205, 194, 142],⟨areaIndex (0,3,5),true,(110723/500000)⟩⟩, .regular ⟨.polynomial 40,[6, 143, 206, 195, 10],⟨areaIndex (0,2,5),false,(106541/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,5),false,(106541/200000)⟩, ⟨areaIndex (0,3,5),true,(110723/500000)⟩, ⟨areaIndex (3,4,8),true,(63341/500000)⟩,
   ⟨areaIndex (2,4,5),true,(141343/1000000)⟩, ⟨areaIndex (1,4,5),true,(12537/100000)⟩, ⟨areaIndex (3,4,7),true,(68017/500000)⟩,
   ⟨areaIndex (1,3,5),false,(168739/200000)⟩, ⟨areaIndex (0,3,5),false,(335363/500000)⟩, ⟨areaIndex (1,2,3),true,(47879/500000)⟩,
   ⟨areaIndex (1,2,4),true,(115789/1000000)⟩, ⟨areaIndex (0,1,4),true,(133939/1000000)⟩, ⟨areaIndex (3,4,5),true,(39083/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 33,[35, 4, 197, 212, 13, 29, 6],⟨areaIndex (0,2,4),true,(17967/100000)⟩⟩, .regular ⟨.polynomial 34,[15, 32, 14, 18, 11, 196, 175],⟨areaIndex (0,2,7),true,(196399/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 19, 6, 197, 203, 33, 176],⟨areaIndex (2,5,7),true,(38747/200000)⟩⟩, .regular ⟨.polynomial 9,[36, 189, 182, 204, 201, 190, 173],⟨areaIndex (1,7,8),true,(131619/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[35, 190, 183, 200, 196, 191, 174],⟨areaIndex (2,7,8),true,(131619/1000000)⟩⟩, .regular ⟨.polynomial 36,[4, 191, 212, 37, 215, 7, 149],⟨areaIndex (0,3,8),true,(189631/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[41, 186, 7, 198, 216, 8, 34],⟨areaIndex (0,4,8),true,(98343/1000000)⟩⟩, .regular ⟨.polynomial 43,[42, 187, 204, 30, 6, 193, 182],⟨areaIndex (2,5,8),true,(18579/125000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 216, 203],⟨areaIndex (0,2,3),true,(382399/1000000)⟩⟩, .regular ⟨.polynomial 15,[209, 5, 193],⟨areaIndex (1,3,8),true,(317619/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[208, 6, 189],⟨areaIndex (1,4,7),true,(317619/1000000)⟩⟩, .regular ⟨.polynomial 17,[206, 6, 195],⟨areaIndex (2,3,8),true,(317619/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(317619/1000000)⟩, ⟨areaIndex (1,4,7),true,(317619/1000000)⟩, ⟨areaIndex (1,3,8),true,(317619/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(382399/1000000)⟩, ⟨areaIndex (2,5,8),true,(18579/125000)⟩, ⟨areaIndex (0,4,8),true,(98343/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(189631/1000000)⟩, ⟨areaIndex (2,7,8),true,(131619/1000000)⟩, ⟨areaIndex (1,7,8),true,(131619/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(38747/200000)⟩, ⟨areaIndex (0,2,7),true,(196399/1000000)⟩, ⟨areaIndex (0,2,4),true,(17967/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 18,[204, 7, 191],⟨areaIndex (2,4,7),true,(317619/1000000)⟩⟩, .regular ⟨.polynomial 20,[15, 199, 193],⟨areaIndex (3,4,5),true,(156341/500000)⟩⟩,
   .regular ⟨.polynomial 21,[22],⟨areaIndex (1,2,5),true,(47879/500000)⟩⟩, .regular ⟨.polynomial 22,[1],⟨areaIndex (2,3,5),false,(343659/500000)⟩⟩,
   .regular ⟨.polynomial 23,[19],⟨areaIndex (2,3,4),false,(858657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[32, 212, 225, 15, 40, 9, 203],⟨areaIndex (5,7,8),true,(20113/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[192, 20, 216, 8, 221, 212, 30],⟨areaIndex (2,8,9),true,(39033/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[2, 24, 6, 214, 234, 33, 29],⟨areaIndex (0,1,7),true,(103889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[3, 25, 7, 215, 5, 221, 24],⟨areaIndex (1,5,7),true,(21741/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[4, 23, 213, 9, 231, 22, 228],⟨areaIndex (0,5,8),true,(106911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[6, 209, 19, 217, 5, 25],⟨areaIndex (2,4,7),false,(121433/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[7, 210, 20, 218, 220, 9],⟨areaIndex (3,4,7),true,(34053/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(34053/250000)⟩, ⟨areaIndex (2,4,7),false,(121433/200000)⟩, ⟨areaIndex (0,5,8),true,(106911/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(21741/100000)⟩, ⟨areaIndex (0,1,7),true,(103889/500000)⟩, ⟨areaIndex (2,8,9),true,(39033/200000)⟩,
   ⟨areaIndex (5,7,8),true,(20113/200000)⟩, ⟨areaIndex (2,3,4),false,(858657/1000000)⟩, ⟨areaIndex (2,3,5),false,(343659/500000)⟩,
   ⟨areaIndex (1,2,5),true,(47879/500000)⟩, ⟨areaIndex (3,4,5),true,(156341/500000)⟩, ⟨areaIndex (2,4,7),true,(317619/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[8, 211, 21, 219, 168, 194],⟨areaIndex (4,5,7),false,(46739/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[2, 204, 20, 217, 222, 1],⟨areaIndex (3,4,8),true,(31791/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[163, 202, 209, 210, 34, 42, 229],⟨areaIndex (1,2,7),true,(4719/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 9, 206, 207, 36, 12, 0],⟨areaIndex (1,2,8),true,(4963/50000)⟩⟩,
   .support 42 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [12, 28] ⟨areaIndex (0,2,3),false,(106351/125000)⟩, .regular ⟨.polynomial 24,[9, 237, 229],⟨areaIndex (0,1,3),true,(196889/500000)⟩⟩,
   .regular ⟨.polynomial 37,[24, 23, 4],⟨areaIndex (0,3,4),true,(207569/500000)⟩⟩, .regular ⟨.polynomial 26,[223, 12, 209],⟨areaIndex (2,4,9),true,(76233/200000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 218, 212],⟨areaIndex (3,4,5),true,(78291/250000)⟩⟩, .regular ⟨.polynomial 38,[3, 37, 245, 235, 39],⟨areaIndex (0,1,4),true,(135013/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[42, 37, 19, 231, 18],⟨areaIndex (1,2,4),true,(116381/1000000)⟩⟩, .regular ⟨.polynomial 2,[0, 229, 238, 232, 206],⟨areaIndex (1,2,3),true,(23957/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(23957/250000)⟩, ⟨areaIndex (1,2,4),true,(116381/1000000)⟩, ⟨areaIndex (0,1,4),true,(135013/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(78291/250000)⟩, ⟨areaIndex (2,4,9),true,(76233/200000)⟩, ⟨areaIndex (0,3,4),true,(207569/500000)⟩,
   ⟨areaIndex (0,1,3),true,(196889/500000)⟩, ⟨areaIndex (0,2,3),false,(106351/125000)⟩, ⟨areaIndex (1,2,8),true,(4963/50000)⟩,
   ⟨areaIndex (1,2,7),true,(4719/50000)⟩, ⟨areaIndex (3,4,8),true,(31791/250000)⟩, ⟨areaIndex (4,5,7),false,(46739/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 39,[211, 20, 27, 3, 233],⟨areaIndex (0,3,5),false,(668113/1000000)⟩⟩, .regular ⟨.polynomial 30,[211, 21, 1, 4, 234],⟨areaIndex (1,3,5),false,(842453/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[235, 225, 233, 5, 22],⟨areaIndex (3,4,7),true,(136277/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 6, 246, 241, 214],⟨areaIndex (1,4,5),true,(62923/500000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 7, 247, 237, 215],⟨areaIndex (2,4,5),true,(142321/1000000)⟩⟩, .regular ⟨.polynomial 4,[216, 185, 40, 8, 238],⟨areaIndex (0,4,5),false,(146599/500000)⟩⟩,
   .regular ⟨.polynomial 5,[239, 221, 234, 3, 19],⟨areaIndex (3,4,8),true,(63587/500000)⟩⟩, .regular ⟨.polynomial 40,[253, 10, 250, 239, 187],⟨areaIndex (0,3,5),true,(110799/500000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 188, 251, 240, 11],⟨areaIndex (0,2,5),false,(529301/1000000)⟩⟩, .regular ⟨.polynomial 33,[36, 5, 242, 257, 14, 30, 7],⟨areaIndex (0,2,4),true,(180921/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[16, 33, 15, 19, 12, 241, 220],⟨areaIndex (0,2,7),true,(24713/125000)⟩⟩, .regular ⟨.polynomial 35,[14, 20, 7, 242, 248, 34, 221],⟨areaIndex (2,5,7),true,(193869/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(193869/1000000)⟩, ⟨areaIndex (0,2,7),true,(24713/125000)⟩, ⟨areaIndex (0,2,4),true,(180921/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(529301/1000000)⟩, ⟨areaIndex (0,3,5),true,(110799/500000)⟩, ⟨areaIndex (3,4,8),true,(63587/500000)⟩,
   ⟨areaIndex (0,4,5),false,(146599/500000)⟩, ⟨areaIndex (2,4,5),true,(142321/1000000)⟩, ⟨areaIndex (1,4,5),true,(62923/500000)⟩,
   ⟨areaIndex (3,4,7),true,(136277/1000000)⟩, ⟨areaIndex (1,3,5),false,(842453/1000000)⟩, ⟨areaIndex (0,3,5),false,(668113/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 9,[37, 234, 227, 249, 246, 235, 218],⟨areaIndex (1,7,8),true,(65811/500000)⟩⟩, .regular ⟨.polynomial 10,[36, 235, 228, 245, 241, 236, 219],⟨areaIndex (2,7,8),true,(65811/500000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 236, 257, 38, 260, 7, 194],⟨areaIndex (0,3,8),true,(190167/1000000)⟩⟩, .regular ⟨.polynomial 41,[42, 231, 7, 243, 261, 8, 35],⟨areaIndex (0,4,8),true,(98933/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[43, 232, 249, 30, 6, 238, 227],⟨areaIndex (2,5,8),true,(74563/500000)⟩⟩, .regular ⟨.polynomial 13,[6, 261, 248],⟨areaIndex (0,2,3),true,(47963/125000)⟩⟩,
   .regular ⟨.polynomial 15,[254, 5, 238],⟨areaIndex (1,3,8),true,(158811/500000)⟩⟩, .regular ⟨.polynomial 16,[253, 6, 234],⟨areaIndex (1,4,7),true,(158811/500000)⟩⟩,
   .regular ⟨.polynomial 17,[251, 6, 240],⟨areaIndex (2,3,8),true,(158811/500000)⟩⟩, .regular ⟨.polynomial 18,[249, 7, 236],⟨areaIndex (2,4,7),true,(158811/500000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 244, 238],⟨areaIndex (3,4,5),true,(156587/500000)⟩⟩, .regular ⟨.polynomial 21,[23],⟨areaIndex (1,2,5),true,(23957/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(23957/250000)⟩, ⟨areaIndex (3,4,5),true,(156587/500000)⟩, ⟨areaIndex (2,4,7),true,(158811/500000)⟩,
   ⟨areaIndex (2,3,8),true,(158811/500000)⟩, ⟨areaIndex (1,4,7),true,(158811/500000)⟩, ⟨areaIndex (1,3,8),true,(158811/500000)⟩,
   ⟨areaIndex (0,2,3),true,(47963/125000)⟩, ⟨areaIndex (2,5,8),true,(74563/500000)⟩, ⟨areaIndex (0,4,8),true,(98933/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(190167/1000000)⟩, ⟨areaIndex (2,7,8),true,(65811/500000)⟩, ⟨areaIndex (1,7,8),true,(65811/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 44,[18],⟨areaIndex (0,1,5),false,(146599/500000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,5),false,(343413/500000)⟩⟩,
   .regular ⟨.polynomial 23,[21],⟨areaIndex (2,3,4),false,(857679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[34, 258, 271, 16, 41, 10, 249],⟨areaIndex (5,7,8),true,(20131/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[238, 21, 262, 9, 267, 258, 32],⟨areaIndex (2,8,9),true,(12209/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,0,5, false⟩,[27, 252, 44, 265, 4, 28],⟨areaIndex (0,5,7),false,(138243/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[3, 27, 8, 261, 281, 36, 32],⟨areaIndex (0,1,7),true,(208941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[4, 28, 9, 262, 7, 268, 27],⟨areaIndex (1,5,7),true,(108819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[5, 25, 260, 11, 278, 24, 275],⟨areaIndex (0,5,8),true,(1671/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[7, 256, 21, 264, 6, 28],⟨areaIndex (2,4,7),false,(30307/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[8, 257, 22, 265, 267, 11],⟨areaIndex (3,4,7),true,(17047/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[9, 258, 23, 266, 215, 241],⟨areaIndex (4,5,7),false,(467307/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(467307/1000000)⟩, ⟨areaIndex (3,4,7),true,(17047/125000)⟩, ⟨areaIndex (2,4,7),false,(30307/50000)⟩,
   ⟨areaIndex (0,5,8),true,(1671/15625)⟩, ⟨areaIndex (1,5,7),true,(108819/500000)⟩, ⟨areaIndex (0,1,7),true,(208941/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(138243/250000)⟩, ⟨areaIndex (2,8,9),true,(12209/62500)⟩, ⟨areaIndex (5,7,8),true,(20131/200000)⟩,
   ⟨areaIndex (2,3,4),false,(857679/1000000)⟩, ⟨areaIndex (2,3,5),false,(343413/500000)⟩, ⟨areaIndex (0,1,5),false,(146599/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[2, 251, 22, 264, 269, 1],⟨areaIndex (3,4,8),true,(31851/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[210, 249, 256, 257, 37, 45, 276],⟨areaIndex (1,2,7),true,(23609/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 10, 253, 254, 39, 14, 0],⟨areaIndex (1,2,8),true,(99439/1000000)⟩⟩, .support 42 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [13, 30] ⟨areaIndex (0,2,3),false,(848909/1000000)⟩,
   .regular ⟨.polynomial 24,[9, 284, 276],⟨areaIndex (0,1,3),true,(394941/1000000)⟩⟩, .regular ⟨.polynomial 37,[26, 25, 4],⟨areaIndex (0,3,4),true,(52063/125000)⟩⟩,
   .regular ⟨.polynomial 26,[270, 13, 256],⟨areaIndex (2,4,9),true,(11917/31250)⟩⟩, .regular ⟨.polynomial 27,[6, 265, 259],⟨areaIndex (3,4,5),true,(78351/250000)⟩⟩,
   .regular ⟨.polynomial 45,[260, 259, 16],⟨areaIndex (4,5,7),true,(57331/200000)⟩⟩, .regular ⟨.polynomial 38,[4, 41, 293, 283, 43],⟨areaIndex (0,1,4),true,(16951/125000)⟩⟩,
   .regular ⟨.polynomial 29,[46, 41, 22, 279, 20],⟨areaIndex (1,2,4),true,(23337/200000)⟩⟩, .regular ⟨.polynomial 2,[0, 277, 286, 280, 254],⟨areaIndex (1,2,3),true,(11983/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(11983/125000)⟩, ⟨areaIndex (1,2,4),true,(23337/200000)⟩, ⟨areaIndex (0,1,4),true,(16951/125000)⟩,
   ⟨areaIndex (4,5,7),true,(57331/200000)⟩, ⟨areaIndex (3,4,5),true,(78351/250000)⟩, ⟨areaIndex (2,4,9),true,(11917/31250)⟩,
   ⟨areaIndex (0,3,4),true,(52063/125000)⟩, ⟨areaIndex (0,1,3),true,(394941/1000000)⟩, ⟨areaIndex (0,2,3),false,(848909/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(99439/1000000)⟩, ⟨areaIndex (1,2,7),true,(23609/250000)⟩, ⟨areaIndex (3,4,8),true,(31851/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 39,[259, 22, 30, 4, 281],⟨areaIndex (0,3,5),false,(666789/1000000)⟩⟩, .regular ⟨.polynomial 30,[259, 23, 1, 5, 282],⟨areaIndex (1,3,5),false,(84177/100000)⟩⟩,
   .regular ⟨.polynomial 31,[283, 273, 281, 6, 24],⟨areaIndex (3,4,7),true,(17051/125000)⟩⟩, .regular ⟨.polynomial 32,[5, 7, 294, 289, 262],⟨areaIndex (1,4,5),true,(126103/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 8, 295, 285, 263],⟨areaIndex (2,4,5),true,(71417/500000)⟩⟩, .regular ⟨.polynomial 4,[264, 233, 43, 9, 286],⟨areaIndex (0,4,5),false,(292571/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[287, 269, 282, 3, 20],⟨areaIndex (3,4,8),true,(127409/1000000)⟩⟩, .regular ⟨.polynomial 40,[301, 11, 298, 287, 235],⟨areaIndex (0,3,5),true,(22167/100000)⟩⟩,
   .regular ⟨.polynomial 46,[26, 236, 299, 44, 11],⟨areaIndex (0,2,5),false,(527393/1000000)⟩⟩, .regular ⟨.polynomial 33,[39, 5, 290, 305, 15, 33, 7],⟨areaIndex (0,2,4),true,(18157/100000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 36, 16, 20, 12, 289, 268],⟨areaIndex (0,2,7),true,(198351/1000000)⟩⟩, .regular ⟨.polynomial 35,[15, 21, 7, 290, 296, 37, 269],⟨areaIndex (2,5,7),true,(96971/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(96971/500000)⟩, ⟨areaIndex (0,2,7),true,(198351/1000000)⟩, ⟨areaIndex (0,2,4),true,(18157/100000)⟩,
   ⟨areaIndex (0,2,5),false,(527393/1000000)⟩, ⟨areaIndex (0,3,5),true,(22167/100000)⟩, ⟨areaIndex (3,4,8),true,(127409/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(292571/1000000)⟩, ⟨areaIndex (2,4,5),true,(71417/500000)⟩, ⟨areaIndex (1,4,5),true,(126103/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(17051/125000)⟩, ⟨areaIndex (1,3,5),false,(84177/100000)⟩, ⟨areaIndex (0,3,5),false,(666789/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 9,[40, 282, 275, 297, 294, 283, 266],⟨areaIndex (1,7,8),true,(131623/1000000)⟩⟩, .regular ⟨.polynomial 10,[39, 283, 276, 293, 289, 284, 267],⟨areaIndex (2,7,8),true,(131623/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 284, 305, 41, 308, 7, 242],⟨areaIndex (0,3,8),true,(190437/1000000)⟩⟩, .regular ⟨.polynomial 41,[45, 279, 7, 291, 309, 8, 37],⟨areaIndex (0,4,8),true,(49611/500000)⟩⟩,
   .regular ⟨.polynomial 43,[46, 280, 297, 31, 6, 286, 275],⟨areaIndex (2,5,8),true,(18671/125000)⟩⟩, .regular ⟨.polynomial 13,[6, 309, 296],⟨areaIndex (0,2,3),true,(384351/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[302, 5, 286],⟨areaIndex (1,3,8),true,(317623/1000000)⟩⟩, .regular ⟨.polynomial 16,[301, 6, 282],⟨areaIndex (1,4,7),true,(317623/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[299, 6, 288],⟨areaIndex (2,3,8),true,(317623/1000000)⟩⟩, .regular ⟨.polynomial 18,[297, 7, 284],⟨areaIndex (2,4,7),true,(317623/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 292, 286],⟨areaIndex (3,4,5),true,(313409/1000000)⟩⟩, .regular ⟨.polynomial 21,[23],⟨areaIndex (1,2,5),true,(11983/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(11983/125000)⟩, ⟨areaIndex (3,4,5),true,(313409/1000000)⟩, ⟨areaIndex (2,4,7),true,(317623/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(317623/1000000)⟩, ⟨areaIndex (1,4,7),true,(317623/1000000)⟩, ⟨areaIndex (1,3,8),true,(317623/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(384351/1000000)⟩, ⟨areaIndex (2,5,8),true,(18671/125000)⟩, ⟨areaIndex (0,4,8),true,(49611/500000)⟩,
   ⟨areaIndex (0,3,8),true,(190437/1000000)⟩, ⟨areaIndex (2,7,8),true,(131623/1000000)⟩, ⟨areaIndex (1,7,8),true,(131623/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 44,[18],⟨areaIndex (0,1,5),false,(292571/1000000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,5),false,(686591/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[21],⟨areaIndex (2,3,4),false,(428583/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[35, 306, 319, 16, 42, 10, 297],⟨areaIndex (5,7,8),true,(50351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[286, 21, 310, 9, 315, 306, 33],⟨areaIndex (2,8,9),true,(12213/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,0,5, false⟩,[27, 300, 45, 313, 4, 28],⟨areaIndex (0,5,7),false,(275889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[3, 27, 8, 309, 329, 37, 32],⟨areaIndex (0,1,7),true,(209507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[4, 24, 307, 10, 325, 23, 322],⟨areaIndex (0,5,8),true,(1337/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[6, 303, 20, 311, 5, 27],⟨areaIndex (2,4,7),false,(60561/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[7, 304, 21, 312, 314, 10],⟨areaIndex (3,4,7),true,(27291/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[8, 305, 22, 313, 262, 288],⟨areaIndex (4,5,7),false,(467267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[2, 298, 21, 311, 316, 1],⟨areaIndex (3,4,8),true,(15941/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(15941/125000)⟩, ⟨areaIndex (4,5,7),false,(467267/1000000)⟩, ⟨areaIndex (3,4,7),true,(27291/200000)⟩,
   ⟨areaIndex (2,4,7),false,(60561/100000)⟩, ⟨areaIndex (0,5,8),true,(1337/12500)⟩, ⟨areaIndex (0,1,7),true,(209507/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(275889/500000)⟩, ⟨areaIndex (2,8,9),true,(12213/62500)⟩, ⟨areaIndex (5,7,8),true,(50351/500000)⟩,
   ⟨areaIndex (2,3,4),false,(428583/500000)⟩, ⟨areaIndex (2,3,5),false,(686591/1000000)⟩, ⟨areaIndex (0,1,5),false,(292571/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[257, 296, 303, 304, 36, 45, 323],⟨areaIndex (1,2,7),true,(9447/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 9, 300, 301, 38, 13, 0],⟨areaIndex (1,2,8),true,(19907/200000)⟩⟩,
   .support 42 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [12, 29] ⟨areaIndex (0,2,3),false,(847897/1000000)⟩, .regular ⟨.polynomial 24,[8, 331, 323],⟨areaIndex (0,1,3),true,(395507/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[25, 24, 4],⟨areaIndex (0,3,4),true,(417187/1000000)⟩⟩, .regular ⟨.polynomial 26,[317, 12, 303],⟨areaIndex (2,4,9),true,(11919/31250)⟩⟩,
   .regular ⟨.polynomial 27,[6, 312, 306],⟨areaIndex (3,4,5),true,(39191/125000)⟩⟩, .regular ⟨.polynomial 45,[307, 306, 15],⟨areaIndex (4,5,7),true,(143351/500000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 40, 340, 330, 42],⟨areaIndex (0,1,4),true,(135923/1000000)⟩⟩, .regular ⟨.polynomial 29,[45, 40, 21, 326, 19],⟨areaIndex (1,2,4),true,(116841/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[0, 324, 333, 327, 301],⟨areaIndex (1,2,3),true,(47941/500000)⟩⟩, .regular ⟨.polynomial 30,[305, 21, 0, 4, 328],⟨areaIndex (1,3,5),false,(420721/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,5),false,(420721/500000)⟩, ⟨areaIndex (1,2,3),true,(47941/500000)⟩, ⟨areaIndex (1,2,4),true,(116841/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(135923/1000000)⟩, ⟨areaIndex (4,5,7),true,(143351/500000)⟩, ⟨areaIndex (3,4,5),true,(39191/125000)⟩,
   ⟨areaIndex (2,4,9),true,(11919/31250)⟩, ⟨areaIndex (0,3,4),true,(417187/1000000)⟩, ⟨areaIndex (0,1,3),true,(395507/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(847897/1000000)⟩, ⟨areaIndex (1,2,8),true,(19907/200000)⟩, ⟨areaIndex (1,2,7),true,(9447/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 31,[329, 319, 327, 5, 22],⟨areaIndex (3,4,7),true,(136471/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 6, 340, 335, 308],⟨areaIndex (1,4,5),true,(789/6250)⟩⟩,
   .regular ⟨.polynomial 4,[40, 7, 341, 331, 309],⟨areaIndex (2,4,5),true,(1431/10000)⟩⟩, .regular ⟨.polynomial 5,[332, 314, 327, 2, 18],⟨areaIndex (3,4,8),true,(12753/100000)⟩⟩,
   .regular ⟨.polynomial 40,[346, 9, 343, 332, 280],⟨areaIndex (0,3,5),true,(55427/250000)⟩⟩, .regular ⟨.polynomial 46,[23, 281, 344, 41, 9],⟨areaIndex (0,2,5),false,(65751/125000)⟩⟩,
   .regular ⟨.polynomial 33,[36, 4, 335, 350, 13, 30, 6],⟨areaIndex (0,2,4),true,(22737/125000)⟩⟩, .regular ⟨.polynomial 34,[15, 33, 14, 18, 10, 334, 313],⟨areaIndex (0,2,7),true,(198673/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 19, 6, 335, 341, 34, 314],⟨areaIndex (2,5,7),true,(96991/500000)⟩⟩, .regular ⟨.polynomial 36,[2, 327, 348, 36, 351, 5, 285],⟨areaIndex (0,3,8),true,(190573/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[40, 322, 5, 334, 352, 6, 32],⟨areaIndex (0,4,8),true,(19873/200000)⟩⟩, .regular ⟨.polynomial 43,[41, 323, 340, 27, 4, 329, 318],⟨areaIndex (2,5,8),true,(149487/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(149487/1000000)⟩, ⟨areaIndex (0,4,8),true,(19873/200000)⟩, ⟨areaIndex (0,3,8),true,(190573/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(96991/500000)⟩, ⟨areaIndex (0,2,7),true,(198673/1000000)⟩, ⟨areaIndex (0,2,4),true,(22737/125000)⟩,
   ⟨areaIndex (0,2,5),false,(65751/125000)⟩, ⟨areaIndex (0,3,5),true,(55427/250000)⟩, ⟨areaIndex (3,4,8),true,(12753/100000)⟩,
   ⟨areaIndex (2,4,5),true,(1431/10000)⟩, ⟨areaIndex (1,4,5),true,(789/6250)⟩, ⟨areaIndex (3,4,7),true,(136471/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 13,[4, 352, 339],⟨areaIndex (0,2,3),true,(384673/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 331, 325],⟨areaIndex (3,4,5),true,(31353/100000)⟩⟩,
   .regular ⟨.polynomial 21,[15],⟨areaIndex (1,2,5),true,(47941/500000)⟩⟩, .regular ⟨.polynomial 22,[1],⟨areaIndex (2,3,5),false,(68647/100000)⟩⟩,
   .regular ⟨.polynomial 23,[13],⟨areaIndex (2,3,4),false,(8569/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[26, 344, 357, 9, 33, 5, 335],⟨areaIndex (5,7,8),true,(50363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[324, 17, 46, 350, 353, 344, 24],⟨areaIndex (2,7,9),true,(122991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[325, 15, 349, 48, 354, 345, 25],⟨areaIndex (2,8,9),true,(195431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[3, 19, 46, 347, 367, 28, 23],⟨areaIndex (0,1,7),true,(209787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[4, 17, 345, 48, 363, 16, 360],⟨areaIndex (0,5,8),true,(13371/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[6, 341, 13, 349, 5, 19],⟨areaIndex (2,4,7),false,(75667/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[7, 342, 14, 350, 352, 9],⟨areaIndex (3,4,7),true,(27299/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(27299/200000)⟩, ⟨areaIndex (2,4,7),false,(75667/125000)⟩, ⟨areaIndex (0,5,8),true,(13371/125000)⟩,
   ⟨areaIndex (0,1,7),true,(209787/1000000)⟩, ⟨areaIndex (2,8,9),true,(195431/1000000)⟩, ⟨areaIndex (2,7,9),true,(122991/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(50363/500000)⟩, ⟨areaIndex (2,3,4),false,(8569/10000)⟩, ⟨areaIndex (2,3,5),false,(68647/100000)⟩,
   ⟨areaIndex (1,2,5),true,(47941/500000)⟩, ⟨areaIndex (3,4,5),true,(31353/100000)⟩, ⟨areaIndex (0,2,3),true,(384673/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[8, 343, 15, 351, 300, 326],⟨areaIndex (4,5,7),false,(233623/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[2, 336, 59, 349, 354, 1],⟨areaIndex (3,4,8),true,(15949/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[295, 334, 341, 342, 27, 36, 361],⟨areaIndex (1,2,7),true,(11811/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 9, 338, 339, 29, 12, 0],⟨areaIndex (1,2,8),true,(1556/15625)⟩⟩,
   .support 42 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [12, 22] ⟨areaIndex (0,2,3),false,(33889/40000)⟩, .regular ⟨.polynomial 24,[8, 369, 361],⟨areaIndex (0,1,3),true,(395787/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[20, 19, 4],⟨areaIndex (0,3,4),true,(41753/100000)⟩⟩, .regular ⟨.polynomial 1,[14, 355, 5],⟨areaIndex (2,3,8),false,(159077/250000)⟩⟩,
   .regular ⟨.polynomial 26,[356, 12, 342],⟨areaIndex (2,4,9),true,(381431/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 351, 345],⟨areaIndex (3,4,5),true,(39199/125000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 32, 378, 368, 34],⟨areaIndex (0,1,4),true,(136083/1000000)⟩⟩, .regular ⟨.polynomial 29,[36, 32, 20, 364, 19],⟨areaIndex (1,2,4),true,(116921/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(116921/1000000)⟩, ⟨areaIndex (0,1,4),true,(136083/1000000)⟩, ⟨areaIndex (3,4,5),true,(39199/125000)⟩,
   ⟨areaIndex (2,4,9),true,(381431/1000000)⟩, ⟨areaIndex (2,3,8),false,(159077/250000)⟩, ⟨areaIndex (0,3,4),true,(41753/100000)⟩,
   ⟨areaIndex (0,1,3),true,(395787/1000000)⟩, ⟨areaIndex (0,2,3),false,(33889/40000)⟩, ⟨areaIndex (1,2,8),true,(1556/15625)⟩,
   ⟨areaIndex (1,2,7),true,(11811/125000)⟩, ⟨areaIndex (3,4,8),true,(15949/125000)⟩, ⟨areaIndex (4,5,7),false,(233623/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 2,[0, 362, 371, 365, 339],⟨areaIndex (1,2,3),true,(23973/250000)⟩⟩, .regular ⟨.polynomial 30,[343, 21, 0, 3, 366],⟨areaIndex (1,3,5),false,(105159/125000)⟩⟩,
   .regular ⟨.polynomial 31,[367, 357, 365, 4, 22],⟨areaIndex (3,4,7),true,(17063/125000)⟩⟩, .regular ⟨.polynomial 32,[4, 5, 378, 373, 346],⟨areaIndex (1,4,5),true,(126309/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[33, 6, 379, 369, 347],⟨areaIndex (2,4,5),true,(71617/500000)⟩⟩, .regular ⟨.polynomial 5,[370, 352, 365, 2, 18],⟨areaIndex (3,4,8),true,(127593/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[384, 8, 381, 370, 318],⟨areaIndex (0,3,5),true,(6929/31250)⟩⟩, .regular ⟨.polynomial 33,[30, 3, 372, 387, 12, 28, 5],⟨areaIndex (0,2,4),true,(182061/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 70, 13, 17, 9, 371, 350],⟨areaIndex (0,2,7),true,(99417/500000)⟩⟩, .regular ⟨.polynomial 35,[11, 18, 5, 372, 378, 71, 351],⟨areaIndex (2,5,7),true,(97001/500000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 364, 385, 73, 388, 4, 322],⟨areaIndex (0,3,8),true,(190643/1000000)⟩⟩, .regular ⟨.polynomial 41,[34, 359, 4, 371, 389, 5, 31],⟨areaIndex (0,4,8),true,(49719/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(49719/500000)⟩, ⟨areaIndex (0,3,8),true,(190643/1000000)⟩, ⟨areaIndex (2,5,7),true,(97001/500000)⟩,
   ⟨areaIndex (0,2,7),true,(99417/500000)⟩, ⟨areaIndex (0,2,4),true,(182061/1000000)⟩, ⟨areaIndex (0,3,5),true,(6929/31250)⟩,
   ⟨areaIndex (3,4,8),true,(127593/1000000)⟩, ⟨areaIndex (2,4,5),true,(71617/500000)⟩, ⟨areaIndex (1,4,5),true,(126309/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(17063/125000)⟩, ⟨areaIndex (1,3,5),false,(105159/125000)⟩, ⟨areaIndex (1,2,3),true,(23973/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 43,[35, 360, 377, 26, 4, 366, 355],⟨areaIndex (2,5,8),true,(149547/1000000)⟩⟩, .regular ⟨.polynomial 47,[377, 357, 367, 30, 0, 364, 17],⟨areaIndex (5,7,9),true,(25157/250000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 390, 377],⟨areaIndex (0,2,3),true,(192417/500000)⟩⟩, .regular ⟨.polynomial 20,[9, 369, 363],⟨areaIndex (3,4,5),true,(313593/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[371, 367, 2],⟨areaIndex (3,5,9),true,(71657/250000)⟩⟩, .regular ⟨.polynomial 21,[16],⟨areaIndex (1,2,5),true,(23973/250000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,5),false,(686407/1000000)⟩⟩, .regular ⟨.polynomial 23,[14],⟨areaIndex (2,3,4),false,(428383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[27, 383, 396, 11, 34, 7, 374],⟨areaIndex (5,7,8),true,(5037/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[363, 18, 85, 389, 392, 383, 24],⟨areaIndex (2,7,9),true,(61497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[364, 16, 388, 87, 393, 384, 25],⟨areaIndex (2,8,9),true,(195439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[3, 20, 85, 386, 406, 29, 24],⟨areaIndex (0,1,7),true,(104963/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(104963/500000)⟩, ⟨areaIndex (2,8,9),true,(195439/1000000)⟩, ⟨areaIndex (2,7,9),true,(61497/500000)⟩,
   ⟨areaIndex (5,7,8),true,(5037/50000)⟩, ⟨areaIndex (2,3,4),false,(428383/500000)⟩, ⟨areaIndex (2,3,5),false,(686407/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(23973/250000)⟩, ⟨areaIndex (3,5,9),true,(71657/250000)⟩, ⟨areaIndex (3,4,5),true,(313593/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(192417/500000)⟩, ⟨areaIndex (5,7,9),true,(25157/250000)⟩, ⟨areaIndex (2,5,8),true,(149547/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[5, 379, 14, 387, 4, 19],⟨areaIndex (2,4,7),false,(605197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[6, 380, 15, 388, 390, 9],⟨areaIndex (3,4,7),true,(34129/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[7, 381, 16, 389, 338, 364],⟨areaIndex (4,5,7),false,(93447/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[2, 374, 97, 387, 392, 1],⟨areaIndex (3,4,8),true,(15953/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[366, 376, 382, 0, 13, 20, 406],⟨areaIndex (0,2,8),true,(38413/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[334, 373, 380, 381, 28, 37, 400],⟨areaIndex (1,2,7),true,(94497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 9, 377, 378, 30, 12, 0],⟨areaIndex (1,2,8),true,(99609/1000000)⟩⟩, .regular ⟨.polynomial 24,[7, 407, 399],⟨areaIndex (0,1,3),true,(197963/500000)⟩⟩,
   .regular ⟨.polynomial 37,[21, 20, 4],⟨areaIndex (0,3,4),true,(83541/200000)⟩⟩, .regular ⟨.polynomial 49,[375, 401, 7],⟨areaIndex (1,4,7),false,(664789/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[14, 394, 6],⟨areaIndex (2,3,8),false,(318071/500000)⟩⟩, .regular ⟨.polynomial 26,[395, 12, 381],⟨areaIndex (2,4,9),true,(381439/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(381439/1000000)⟩, ⟨areaIndex (2,3,8),false,(318071/500000)⟩, ⟨areaIndex (1,4,7),false,(664789/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(83541/200000)⟩, ⟨areaIndex (0,1,3),true,(197963/500000)⟩, ⟨areaIndex (1,2,8),true,(99609/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(94497/1000000)⟩, ⟨areaIndex (0,2,8),true,(38413/250000)⟩, ⟨areaIndex (3,4,8),true,(15953/125000)⟩,
   ⟨areaIndex (4,5,7),false,(93447/200000)⟩, ⟨areaIndex (3,4,7),true,(34129/250000)⟩, ⟨areaIndex (2,4,7),false,(605197/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 27,[8, 390, 384],⟨areaIndex (3,4,5),true,(39203/125000)⟩⟩, .regular ⟨.polynomial 45,[385, 384, 16],⟨areaIndex (4,5,7),true,(14337/50000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 34, 418, 408, 36],⟨areaIndex (0,1,4),true,(34041/250000)⟩⟩, .regular ⟨.polynomial 29,[38, 34, 21, 404, 20],⟨areaIndex (1,2,4),true,(58481/500000)⟩⟩,
   .regular ⟨.polynomial 2,[0, 402, 411, 405, 379],⟨areaIndex (1,2,3),true,(95897/1000000)⟩⟩, .regular ⟨.polynomial 30,[383, 22, 0, 4, 406],⟨areaIndex (1,3,5),false,(26287/31250)⟩⟩,
   .regular ⟨.polynomial 31,[407, 397, 405, 5, 23],⟨areaIndex (3,4,7),true,(136521/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 6, 418, 413, 386],⟨areaIndex (1,4,5),true,(15793/125000)⟩⟩,
   .regular ⟨.polynomial 4,[36, 7, 419, 409, 387],⟨areaIndex (2,4,5),true,(71651/500000)⟩⟩, .regular ⟨.polynomial 50,[11, 357, 1, 107, 7],⟨areaIndex (1,2,4),false,(569491/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[411, 393, 406, 3, 21],⟨areaIndex (3,4,8),true,(1021/8000)⟩⟩, .regular ⟨.polynomial 40,[425, 10, 422, 411, 359],⟨areaIndex (0,3,5),true,(221737/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(221737/1000000)⟩, ⟨areaIndex (3,4,8),true,(1021/8000)⟩, ⟨areaIndex (1,2,4),false,(569491/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(71651/500000)⟩, ⟨areaIndex (1,4,5),true,(15793/125000)⟩, ⟨areaIndex (3,4,7),true,(136521/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(26287/31250)⟩, ⟨areaIndex (1,2,3),true,(95897/1000000)⟩, ⟨areaIndex (1,2,4),true,(58481/500000)⟩,
   ⟨areaIndex (0,1,4),true,(34041/250000)⟩, ⟨areaIndex (4,5,7),true,(14337/50000)⟩, ⟨areaIndex (3,4,5),true,(39203/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 46,[426, 10, 423, 38, 360],⟨areaIndex (0,5,7),true,(146107/1000000)⟩⟩, .regular ⟨.polynomial 33,[34, 5, 414, 429, 16, 31, 7],⟨areaIndex (0,2,4),true,(36429/200000)⟩⟩,
   .regular ⟨.polynomial 51,[404, 14, 400, 5, 33, 410, 30],⟨areaIndex (5,8,9),true,(59591/500000)⟩⟩, .regular ⟨.polynomial 35,[14, 21, 7, 414, 420, 113, 393],⟨areaIndex (2,5,7),true,(48503/250000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 406, 427, 115, 430, 5, 364],⟨areaIndex (0,3,8),true,(95339/500000)⟩⟩, .regular ⟨.polynomial 52,[38, 397, 0, 31, 24, 404, 18],⟨areaIndex (0,7,9),true,(115589/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[430, 0, 405],⟨areaIndex (0,3,9),true,(301589/1000000)⟩⟩, .regular ⟨.polynomial 20,[8, 409, 403],⟨areaIndex (3,4,5),true,(2509/8000)⟩⟩,
   .regular ⟨.polynomial 54,[404, 402, 5],⟨areaIndex (4,5,9),true,(152591/500000)⟩⟩, .regular ⟨.polynomial 22,[1],⟨areaIndex (2,3,5),false,(5491/8000)⟩⟩,
   .regular ⟨.polynomial 23,[13],⟨areaIndex (2,3,4),false,(428349/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[0, 12, 419, 122, 437, 11, 434],⟨areaIndex (0,5,8),true,(4279/40000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(4279/40000)⟩, ⟨areaIndex (2,3,4),false,(428349/500000)⟩, ⟨areaIndex (2,3,5),false,(5491/8000)⟩,
   ⟨areaIndex (4,5,9),true,(152591/500000)⟩, ⟨areaIndex (3,4,5),true,(2509/8000)⟩, ⟨areaIndex (0,3,9),true,(301589/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(115589/1000000)⟩, ⟨areaIndex (0,3,8),true,(95339/500000)⟩, ⟨areaIndex (2,5,7),true,(48503/250000)⟩,
   ⟨areaIndex (5,8,9),true,(59591/500000)⟩, ⟨areaIndex (0,2,4),true,(36429/200000)⟩, ⟨areaIndex (0,5,7),true,(146107/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[2, 415, 8, 423, 1, 15],⟨areaIndex (2,4,7),false,(302563/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[3, 416, 9, 424, 426, 5],⟨areaIndex (3,4,7),true,(136527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[1, 409, 132, 422, 427, 0],⟨areaIndex (3,4,8),true,(127641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[368, 407, 414, 415, 22, 32, 434],⟨areaIndex (1,2,7),true,(47251/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(47251/500000)⟩, ⟨areaIndex (3,4,8),true,(127641/1000000)⟩, ⟨areaIndex (3,4,7),true,(136527/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(302563/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(197963/500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(221737/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(95339/500000)⟩, ⟨areaIndex (0,3,9),true,(301589/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(146107/1000000)⟩, ⟨areaIndex (0,5,8),true,(4279/40000)⟩,
   ⟨areaIndex (0,7,9),true,(115589/1000000)⟩, ⟨areaIndex (1,2,4),false,(569491/1000000)⟩, ⟨areaIndex (1,2,7),true,(47251/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(317623/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(2509/8000)⟩, ⟨areaIndex (3,4,7),true,(136527/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(127641/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,7),true,(14337/50000)⟩, ⟨areaIndex (4,5,9),true,(152591/500000)⟩, ⟨areaIndex (5,8,9),true,(59591/500000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmmmStage0
