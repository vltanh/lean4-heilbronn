module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_FH/rmpmpmpmpm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmpmpmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(419613/500000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(135963/200000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((68679/200000),(907/1000)), ((174103/1000000),(403849/500000)), ((21133/200000),(578449/1000000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(21631/40000))]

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
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) false, Bracket.fact (1,4,8) true,
   Bracket.fact (4,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩, ⟨areaIndex (1,4,5),false,(135963/200000)⟩,
   ⟨areaIndex (0,4,5),false,(119666066931/200000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(166338023127/250000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(164275547/500000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173907727/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (135963/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (119666066931/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (166338023127/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (164275547/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨5,0,1,3,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .six 1 4 0 3 5 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .six 2 3 4 5 7 9

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 3 5 0 1 4 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 3 5 0 2 4 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 3 5 0 4 8 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,1,4,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,2,4,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,3,4,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,4,8,9)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,4,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (3,5,7,9)

def clause13 : Clause := [(relation13.index facts false).getD []]

def terms14 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[(1,3,4),(3,4,9)]), ((-1023/1000),[(1,3,4)]), ((-1023/1000),[(1,4,9)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,1,3) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,1,4) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,2,3) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,2,4) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,4,7) 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (0,4,9) 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (1,3,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,3,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (3,8,9) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 0 4 1 3 5 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 0 4 3 5 8 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 1 3 0 4 7 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 4 9 0 3 5 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 7 9 1 3 4 5

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,3,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (4,5,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def terms37 : SignedPoly := [((1),[(1,3,8),(3,8,9)]), ((-1023/1000),[(1,3,8)]), ((-1023/1000),[(1,8,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms38 : SignedPoly := [((1),[(3,8,9),(1,3,8)]), ((-1023/1000),[(3,8,9)]), ((-1023/1000),[(1,3,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation39 : Relation := .fan (1,3,5) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (4,5,7) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 1 3 4 5 7 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨9,2,4,5,7⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 4 7 1 3 5 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,3,4,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 0 4 2 3 5 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 3 5 2 4 7 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (2,3,4,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,4,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 1 9 2 3 4 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (1,3,5,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   clause14_holds S hbox hs,
   clause15_holds S hbox hs,
   clause16_holds S hbox hs,
   clause17_holds S hbox hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 32, 11],⟨areaIndex (1,5,8),false,(98763/200000)⟩⟩, .regular ⟨.polynomial 1,[54, 17, 42, 38, 0],⟨areaIndex (0,3,5),true,(95853/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[39, 13, 35, 18, 2],⟨areaIndex (1,5,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 3,[1, 35, 19, 57, 44, 41, 5],⟨areaIndex (0,3,8),true,(96227/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[16, 30, 12, 33, 14, 32, 5],⟨areaIndex (5,7,9),true,(13021/125000)⟩⟩, .regular ⟨.polynomial 5,[59, 21, 37, 3, 48, 42, 5],⟨areaIndex (0,1,8),true,(125927/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 22, 31, 4, 49, 35, 6],⟨areaIndex (0,2,8),true,(125927/1000000)⟩⟩, .regular ⟨.polynomial 7,[50, 22, 14, 5, 49, 23, 7],⟨areaIndex (0,8,9),true,(104117/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 51, 40],⟨areaIndex (0,1,4),true,(311927/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 52, 34],⟨areaIndex (0,2,4),true,(311927/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 53, 29],⟨areaIndex (0,3,4),true,(282227/1000000)⟩⟩, .regular ⟨.polynomial 11,[54, 3, 18],⟨areaIndex (0,4,9),true,(290117/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(290117/1000000)⟩, ⟨areaIndex (0,3,4),true,(282227/1000000)⟩, ⟨areaIndex (0,2,4),true,(311927/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(311927/1000000)⟩, ⟨areaIndex (0,8,9),true,(104117/1000000)⟩, ⟨areaIndex (0,2,8),true,(125927/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(125927/1000000)⟩, ⟨areaIndex (5,7,9),true,(13021/125000)⟩, ⟨areaIndex (0,3,8),true,(96227/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(13833/125000)⟩, ⟨areaIndex (0,3,5),true,(95853/1000000)⟩, ⟨areaIndex (1,5,8),false,(98763/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 9, 23],⟨areaIndex (1,4,5),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 13,[30, 26, 8],⟨areaIndex (3,5,9),true,(36271/125000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (0,1,3),false,(717773/1000000)⟩⟩, .regular ⟨.polynomial 14,[70],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 15,[7],⟨areaIndex (1,3,4),false,(688073/1000000)⟩⟩, .regular ⟨.polynomial 16,[27],⟨areaIndex (3,4,9),false,(601137/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[36],⟨areaIndex (4,5,9),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 17,[40],⟨areaIndex (3,5,9),false,(601137/1000000)⟩⟩,
   .support 18 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (1023/1000)⟩ [58, 2] ⟨areaIndex (1,4,9),true,(135487/1000000)⟩, .support 19 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [58, 1] ⟨areaIndex (1,5,9),true,(85767/500000)⟩,
   .regular ⟨.polynomial 20,[43],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[29, 55, 66, 17, 8, 6],⟨areaIndex (1,3,8),false,(24473/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(24473/40000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,5,9),true,(85767/500000)⟩,
   ⟨areaIndex (1,4,9),true,(135487/1000000)⟩, ⟨areaIndex (3,5,9),false,(601137/1000000)⟩, ⟨areaIndex (4,5,9),false,(601137/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(601137/1000000)⟩, ⟨areaIndex (1,3,4),false,(688073/1000000)⟩, ⟨areaIndex (0,3,4),false,(721/1000)⟩,
   ⟨areaIndex (0,1,3),false,(717773/1000000)⟩, ⟨areaIndex (3,5,9),true,(36271/125000)⟩, ⟨areaIndex (1,4,5),true,(37083/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[30, 56, 67, 18, 77, 26],⟨areaIndex (1,5,8),false,(476773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[1, 39, 56, 61, 78, 23, 66],⟨areaIndex (0,5,7),true,(93433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[28, 37, 23, 58, 56, 34, 21],⟨areaIndex (7,8,9),true,(94527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[27, 38, 43, 46, 82, 18, 80],⟨areaIndex (0,1,8),true,(157479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[28, 39, 44, 47, 79, 18, 77],⟨areaIndex (0,2,8),true,(157479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[29, 40, 45, 48, 76, 73, 3],⟨areaIndex (0,7,8),true,(122687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[30, 41, 46, 49, 76, 18, 70],⟨areaIndex (0,8,9),true,(77003/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[31, 42, 47, 50, 68, 18],⟨areaIndex (1,5,8),true,(28369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[32, 43, 48, 51, 66, 11, 10],⟨areaIndex (1,8,9),true,(112271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[33, 44, 49, 52, 15, 13],⟨areaIndex (3,8,9),false,(252707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[16, 42, 47, 54, 89, 25, 86],⟨areaIndex (0,1,7),true,(38911/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[17, 43, 48, 55, 86, 25, 83],⟨areaIndex (0,2,7),true,(38911/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(38911/250000)⟩, ⟨areaIndex (0,1,7),true,(38911/250000)⟩, ⟨areaIndex (3,8,9),false,(252707/500000)⟩,
   ⟨areaIndex (1,8,9),true,(112271/1000000)⟩, ⟨areaIndex (1,5,8),true,(28369/250000)⟩, ⟨areaIndex (0,8,9),true,(77003/500000)⟩,
   ⟨areaIndex (0,7,8),true,(122687/1000000)⟩, ⟨areaIndex (0,2,8),true,(157479/1000000)⟩, ⟨areaIndex (0,1,8),true,(157479/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(94527/1000000)⟩, ⟨areaIndex (0,5,7),true,(93433/1000000)⟩, ⟨areaIndex (1,5,8),false,(476773/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[18, 44, 49, 56, 71, 68, 3],⟨areaIndex (1,7,8),true,(31189/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[19, 45, 50, 57, 64, 62, 59],⟨areaIndex (2,7,8),true,(4871/40000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 85, 74],⟨areaIndex (0,1,3),true,(85411/250000)⟩⟩, .regular ⟨.polynomial 22,[11, 82, 71],⟨areaIndex (0,1,4),true,(343479/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 87, 68],⟨areaIndex (0,2,3),true,(85411/250000)⟩⟩, .regular ⟨.polynomial 24,[12, 84, 66],⟨areaIndex (0,2,4),true,(343479/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[85, 12, 51],⟨areaIndex (0,4,7),true,(308687/1000000)⟩⟩, .regular ⟨.polynomial 26,[86, 12, 50],⟨areaIndex (0,4,9),true,(170003/500000)⟩⟩,
   .regular ⟨.polynomial 27,[80, 7, 58],⟨areaIndex (1,3,8),true,(77689/250000)⟩⟩, .regular ⟨.polynomial 0,[77, 13, 56],⟨areaIndex (1,4,5),true,(74869/250000)⟩⟩,
   .regular ⟨.polynomial 28,[74, 8, 60],⟨areaIndex (2,3,8),true,(12311/40000)⟩⟩, .regular ⟨.polynomial 29,[61, 60, 20],⟨areaIndex (3,8,9),true,(280527/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(280527/1000000)⟩, ⟨areaIndex (2,3,8),true,(12311/40000)⟩, ⟨areaIndex (1,4,5),true,(74869/250000)⟩,
   ⟨areaIndex (1,3,8),true,(77689/250000)⟩, ⟨areaIndex (0,4,9),true,(170003/500000)⟩, ⟨areaIndex (0,4,7),true,(308687/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(343479/1000000)⟩, ⟨areaIndex (0,2,3),true,(85411/250000)⟩, ⟨areaIndex (0,1,4),true,(343479/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(85411/250000)⟩, ⟨areaIndex (2,7,8),true,(4871/40000)⟩, ⟨areaIndex (1,7,8),true,(31189/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 1,[101, 64, 89, 85, 23],⟨areaIndex (0,3,5),true,(99279/1000000)⟩⟩, .regular ⟨.polynomial 30,[86, 92, 65, 9, 4, 94, 33],⟨areaIndex (1,5,8),true,(69021/500000)⟩⟩,
   .regular ⟨.polynomial 31,[66, 6, 2, 95, 36, 93, 34],⟨areaIndex (5,8,9),true,(117469/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 85, 59, 12, 7, 87, 34],⟨areaIndex (0,7,9),true,(66927/500000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 59, 68, 8, 93, 70, 33],⟨areaIndex (0,3,8),true,(111123/1000000)⟩⟩, .regular ⟨.polynomial 34,[74, 83, 7, 66, 90, 61, 36],⟨areaIndex (5,7,9),true,(16801/125000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 97, 73],⟨areaIndex (0,3,4),true,(297123/1000000)⟩⟩, .regular ⟨.polynomial 35,[102, 3, 68],⟨areaIndex (0,3,9),true,(159927/500000)⟩⟩,
   .regular ⟨.polynomial 12,[88, 6, 67],⟨areaIndex (1,4,5),true,(162021/500000)⟩⟩, .regular ⟨.polynomial 13,[74, 70, 3],⟨areaIndex (3,5,9),true,(40051/125000)⟩⟩,
   .regular ⟨.polynomial 36,[69, 65, 7],⟨areaIndex (4,5,9),true,(303469/1000000)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (0,1,3),false,(702877/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(702877/1000000)⟩, ⟨areaIndex (4,5,9),true,(303469/1000000)⟩, ⟨areaIndex (3,5,9),true,(40051/125000)⟩,
   ⟨areaIndex (1,4,5),true,(162021/500000)⟩, ⟨areaIndex (0,3,9),true,(159927/500000)⟩, ⟨areaIndex (0,3,4),true,(297123/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(16801/125000)⟩, ⟨areaIndex (0,3,8),true,(111123/1000000)⟩, ⟨areaIndex (0,7,9),true,(66927/500000)⟩,
   ⟨areaIndex (5,8,9),true,(117469/1000000)⟩, ⟨areaIndex (1,5,8),true,(69021/500000)⟩, ⟨areaIndex (0,3,5),true,(99279/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 14,[21],⟨areaIndex (0,3,4),false,(164589/250000)⟩⟩, .regular ⟨.polynomial 15,[21],⟨areaIndex (1,3,4),false,(656521/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3],⟨areaIndex (3,4,9),false,(144167/250000)⟩⟩, .regular ⟨.polynomial 17,[5],⟨areaIndex (3,4,5),false,(559729/1000000)⟩⟩,
   .support 37 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [19, 30] ⟨areaIndex (1,8,9),true,(78613/500000)⟩, .support 38 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [17, 41] ⟨areaIndex (1,3,9),true,(7047/62500)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[6, 102, 113, 31, 107, 16, 82],⟨areaIndex (5,7,8),true,(98959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[73, 99, 110, 39, 7, 5],⟨areaIndex (1,3,8),false,(593661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[74, 100, 111, 40, 16, 98, 76],⟨areaIndex (7,8,9),true,(9871/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[1, 83, 32, 105, 122, 20, 110],⟨areaIndex (0,5,7),true,(94319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[6, 81, 86, 89, 31, 30, 123],⟨areaIndex (0,1,8),true,(17593/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[7, 82, 87, 90, 30, 29, 120],⟨areaIndex (0,2,8),true,(17593/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(17593/100000)⟩, ⟨areaIndex (0,1,8),true,(17593/100000)⟩, ⟨areaIndex (0,5,7),true,(94319/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(9871/100000)⟩, ⟨areaIndex (1,3,8),false,(593661/1000000)⟩, ⟨areaIndex (5,7,8),true,(98959/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(7047/62500)⟩, ⟨areaIndex (1,8,9),true,(78613/500000)⟩, ⟨areaIndex (3,4,5),false,(559729/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(144167/250000)⟩, ⟨areaIndex (1,3,4),false,(656521/1000000)⟩, ⟨areaIndex (0,3,4),false,(164589/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[8, 83, 88, 91, 119, 29, 2],⟨areaIndex (0,7,8),true,(25811/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[9, 84, 89, 92, 17, 29, 113],⟨areaIndex (0,8,9),true,(42933/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[10, 85, 90, 93, 11, 54],⟨areaIndex (3,8,9),false,(62149/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[12, 83, 88, 95, 36, 35, 127],⟨areaIndex (0,1,7),true,(86747/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[13, 84, 89, 96, 35, 34, 124],⟨areaIndex (0,2,7),true,(86747/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[14, 85, 90, 97, 114, 20, 55],⟨areaIndex (1,5,7),true,(58887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[15, 86, 91, 98, 33, 110, 13],⟨areaIndex (1,7,8),true,(5539/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[16, 87, 92, 99, 32, 104, 101],⟨areaIndex (2,7,8),true,(127637/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 127, 116],⟨areaIndex (0,1,3),true,(179747/500000)⟩⟩, .regular ⟨.polynomial 22,[10, 124, 113],⟨areaIndex (0,1,4),true,(36193/100000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 129, 110],⟨areaIndex (0,2,3),true,(179747/500000)⟩⟩, .regular ⟨.polynomial 24,[11, 126, 108],⟨areaIndex (0,2,4),true,(36193/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(36193/100000)⟩, ⟨areaIndex (0,2,3),true,(179747/500000)⟩, ⟨areaIndex (0,1,4),true,(36193/100000)⟩,
   ⟨areaIndex (0,1,3),true,(179747/500000)⟩, ⟨areaIndex (2,7,8),true,(127637/1000000)⟩, ⟨areaIndex (1,7,8),true,(5539/40000)⟩,
   ⟨areaIndex (1,5,7),true,(58887/250000)⟩, ⟨areaIndex (0,2,7),true,(86747/500000)⟩, ⟨areaIndex (0,1,7),true,(86747/500000)⟩,
   ⟨areaIndex (3,8,9),false,(62149/125000)⟩, ⟨areaIndex (0,8,9),true,(42933/250000)⟩, ⟨areaIndex (0,7,8),true,(25811/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[127, 11, 93],⟨areaIndex (0,4,7),true,(63011/200000)⟩⟩, .regular ⟨.polynomial 26,[128, 11, 92],⟨areaIndex (0,4,9),true,(89433/250000)⟩⟩,
   .regular ⟨.polynomial 39,[122, 8, 103],⟨areaIndex (1,3,5),true,(105387/250000)⟩⟩, .regular ⟨.polynomial 27,[123, 8, 101],⟨areaIndex (1,3,8),true,(12979/40000)⟩⟩,
   .regular ⟨.polynomial 28,[116, 8, 102],⟨areaIndex (2,3,8),true,(313637/1000000)⟩⟩, .regular ⟨.polynomial 29,[103, 102, 20],⟨areaIndex (3,8,9),true,(28471/100000)⟩⟩,
   .regular ⟨.polynomial 40,[101, 99, 23],⟨areaIndex (4,5,7),true,(284959/1000000)⟩⟩, .regular ⟨.polynomial 1,[144, 107, 132, 4, 66],⟨areaIndex (0,3,5),true,(6273/62500)⟩⟩,
   .regular ⟨.polynomial 30,[5, 135, 108, 10, 4, 137, 31],⟨areaIndex (1,5,8),true,(15651/100000)⟩⟩, .regular ⟨.polynomial 31,[109, 7, 3, 138, 35, 136, 32],⟨areaIndex (5,8,9),true,(136013/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 28, 102, 13, 8, 130, 32],⟨areaIndex (0,7,9),true,(155707/1000000)⟩⟩, .regular ⟨.polynomial 41,[4, 29, 103, 8, 36, 131, 33],⟨areaIndex (5,7,9),true,(75821/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(75821/500000)⟩, ⟨areaIndex (0,7,9),true,(155707/1000000)⟩, ⟨areaIndex (5,8,9),true,(136013/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(15651/100000)⟩, ⟨areaIndex (0,3,5),true,(6273/62500)⟩, ⟨areaIndex (4,5,7),true,(284959/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(28471/100000)⟩, ⟨areaIndex (2,3,8),true,(313637/1000000)⟩, ⟨areaIndex (1,3,8),true,(12979/40000)⟩,
   ⟨areaIndex (1,3,5),true,(105387/250000)⟩, ⟨areaIndex (0,4,9),true,(89433/250000)⟩, ⟨areaIndex (0,4,7),true,(63011/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[4, 103, 112, 10, 137, 114, 77],⟨areaIndex (0,3,8),true,(57017/500000)⟩⟩, .regular ⟨.polynomial 10,[0, 140, 116],⟨areaIndex (0,3,4),true,(150017/500000)⟩⟩,
   .regular ⟨.polynomial 35,[145, 3, 111],⟨areaIndex (0,3,9),true,(341707/1000000)⟩⟩, .regular ⟨.polynomial 12,[131, 6, 110],⟨areaIndex (1,4,5),true,(34251/100000)⟩⟩,
   .regular ⟨.polynomial 13,[117, 113, 4],⟨areaIndex (3,5,9),true,(168821/500000)⟩⟩, .regular ⟨.polynomial 36,[112, 108, 7],⟨areaIndex (4,5,9),true,(322013/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4],⟨areaIndex (0,1,3),false,(349983/500000)⟩⟩, .regular ⟨.polynomial 14,[22],⟨areaIndex (0,3,4),false,(320253/500000)⟩⟩,
   .regular ⟨.polynomial 15,[22],⟨areaIndex (1,3,4),false,(63807/100000)⟩⟩, .regular ⟨.polynomial 16,[3],⟨areaIndex (3,4,9),false,(139531/250000)⟩⟩,
   .regular ⟨.polynomial 17,[5],⟨areaIndex (3,4,5),false,(108499/200000)⟩⟩, .support 19 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [20, 87] ⟨areaIndex (1,5,9),true,(173837/1000000)⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(173837/1000000)⟩, ⟨areaIndex (3,4,5),false,(108499/200000)⟩, ⟨areaIndex (3,4,9),false,(139531/250000)⟩,
   ⟨areaIndex (1,3,4),false,(63807/100000)⟩, ⟨areaIndex (0,3,4),false,(320253/500000)⟩, ⟨areaIndex (0,1,3),false,(349983/500000)⟩,
   ⟨areaIndex (4,5,9),true,(322013/1000000)⟩, ⟨areaIndex (3,5,9),true,(168821/500000)⟩, ⟨areaIndex (1,4,5),true,(34251/100000)⟩,
   ⟨areaIndex (0,3,9),true,(341707/1000000)⟩, ⟨areaIndex (0,3,4),true,(150017/500000)⟩, ⟨areaIndex (0,3,8),true,(57017/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.support 37 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [20, 33] ⟨areaIndex (1,8,9),true,(6671/40000)⟩, .support 38 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [19, 41] ⟨areaIndex (1,3,9),true,(1867/15625)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[7, 146, 157, 34, 151, 17, 126],⟨areaIndex (5,7,8),true,(50719/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[8, 147, 158, 35, 151, 3, 91],⟨areaIndex (5,7,9),false,(202973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[118, 144, 155, 41, 9, 7],⟨areaIndex (1,3,8),false,(292881/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[119, 145, 156, 42, 18, 143, 121],⟨areaIndex (7,8,9),true,(25441/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[1, 128, 35, 150, 167, 22, 155],⟨areaIndex (0,5,7),true,(94741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[8, 126, 131, 134, 34, 33, 168],⟨areaIndex (0,1,8),true,(184787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[9, 127, 132, 135, 33, 32, 165],⟨areaIndex (0,2,8),true,(184787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[10, 128, 133, 136, 164, 32, 2],⟨areaIndex (0,7,8),true,(26273/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[11, 129, 134, 137, 19, 32, 158],⟨areaIndex (0,8,9),true,(90509/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[12, 130, 135, 138, 13, 99],⟨areaIndex (3,8,9),false,(490711/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(490711/1000000)⟩, ⟨areaIndex (0,8,9),true,(90509/500000)⟩, ⟨areaIndex (0,7,8),true,(26273/200000)⟩,
   ⟨areaIndex (0,2,8),true,(184787/1000000)⟩, ⟨areaIndex (0,1,8),true,(184787/1000000)⟩, ⟨areaIndex (0,5,7),true,(94741/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(25441/250000)⟩, ⟨areaIndex (1,3,8),false,(292881/500000)⟩, ⟨areaIndex (5,7,9),false,(202973/500000)⟩,
   ⟨areaIndex (5,7,8),true,(50719/500000)⟩, ⟨areaIndex (1,3,9),true,(1867/15625)⟩, ⟨areaIndex (1,8,9),true,(6671/40000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[14, 128, 133, 140, 39, 38, 172],⟨areaIndex (0,1,7),true,(182217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[15, 129, 134, 141, 38, 37, 169],⟨areaIndex (0,2,7),true,(182217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[16, 130, 135, 142, 35, 22, 14],⟨areaIndex (1,5,7),true,(121609/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[17, 131, 136, 143, 35, 155, 14],⟨areaIndex (1,7,8),true,(143863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[18, 132, 137, 144, 35, 149, 146],⟨areaIndex (2,7,8),true,(32441/250000)⟩⟩, .regular ⟨.polynomial 21,[4, 172, 161],⟨areaIndex (0,1,3),true,(368217/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 169, 158],⟨areaIndex (0,1,4),true,(370787/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 174, 155],⟨areaIndex (0,2,3),true,(368217/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 171, 153],⟨areaIndex (0,2,4),true,(370787/1000000)⟩⟩, .regular ⟨.polynomial 25,[172, 11, 138],⟨areaIndex (0,4,7),true,(63473/200000)⟩⟩,
   .regular ⟨.polynomial 26,[173, 11, 137],⟨areaIndex (0,4,9),true,(183509/500000)⟩⟩, .regular ⟨.polynomial 39,[167, 8, 148],⟨areaIndex (1,3,5),true,(214609/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(214609/500000)⟩, ⟨areaIndex (0,4,9),true,(183509/500000)⟩, ⟨areaIndex (0,4,7),true,(63473/200000)⟩,
   ⟨areaIndex (0,2,4),true,(370787/1000000)⟩, ⟨areaIndex (0,2,3),true,(368217/1000000)⟩, ⟨areaIndex (0,1,4),true,(370787/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(368217/1000000)⟩, ⟨areaIndex (2,7,8),true,(32441/250000)⟩, ⟨areaIndex (1,7,8),true,(143863/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(121609/500000)⟩, ⟨areaIndex (0,2,7),true,(182217/1000000)⟩, ⟨areaIndex (0,1,7),true,(182217/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 27,[168, 8, 146],⟨areaIndex (1,3,8),true,(329863/1000000)⟩⟩, .regular ⟨.polynomial 28,[161, 8, 147],⟨areaIndex (2,3,8),true,(78941/250000)⟩⟩,
   .regular ⟨.polynomial 29,[148, 147, 20],⟨areaIndex (3,8,9),true,(71941/250000)⟩⟩, .regular ⟨.polynomial 40,[146, 144, 24],⟨areaIndex (4,5,7),true,(143719/500000)⟩⟩,
   .regular ⟨.polynomial 1,[189, 152, 177, 4, 111],⟨areaIndex (0,3,5),true,(12733/125000)⟩⟩, .regular ⟨.polynomial 42,[161, 145, 160, 35, 25],⟨areaIndex (2,4,9),true,(95077/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 181, 154, 11, 5, 183, 34],⟨areaIndex (1,5,8),true,(82027/500000)⟩⟩, .regular ⟨.polynomial 31,[155, 8, 4, 184, 38, 182, 35],⟨areaIndex (5,8,9),true,(144097/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 30, 148, 14, 9, 176, 35],⟨areaIndex (0,7,9),true,(166593/1000000)⟩⟩, .regular ⟨.polynomial 41,[5, 31, 149, 9, 39, 177, 36],⟨areaIndex (5,7,9),true,(4083/25000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 150, 34, 162, 32, 6, 122],⟨areaIndex (1,4,7),true,(15043/100000)⟩⟩, .regular ⟨.polynomial 33,[6, 150, 159, 12, 184, 161, 124],⟨areaIndex (0,3,8),true,(57851/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(57851/500000)⟩, ⟨areaIndex (1,4,7),true,(15043/100000)⟩, ⟨areaIndex (5,7,9),true,(4083/25000)⟩,
   ⟨areaIndex (0,7,9),true,(166593/1000000)⟩, ⟨areaIndex (5,8,9),true,(144097/1000000)⟩, ⟨areaIndex (1,5,8),true,(82027/500000)⟩,
   ⟨areaIndex (2,4,9),true,(95077/1000000)⟩, ⟨areaIndex (0,3,5),true,(12733/125000)⟩, ⟨areaIndex (4,5,7),true,(143719/500000)⟩,
   ⟨areaIndex (3,8,9),true,(71941/250000)⟩, ⟨areaIndex (2,3,8),true,(78941/250000)⟩, ⟨areaIndex (1,3,8),true,(329863/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 10,[0, 187, 163],⟨areaIndex (0,3,4),true,(150851/500000)⟩⟩, .regular ⟨.polynomial 35,[192, 4, 158],⟨areaIndex (0,3,9),true,(352593/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[182, 3, 166],⟨areaIndex (1,3,4),true,(33643/100000)⟩⟩, .regular ⟨.polynomial 12,[179, 8, 158],⟨areaIndex (1,4,5),true,(175027/500000)⟩⟩,
   .regular ⟨.polynomial 13,[165, 161, 6],⟨areaIndex (3,5,9),true,(8733/25000)⟩⟩, .regular ⟨.polynomial 36,[160, 156, 9],⟨areaIndex (4,5,9),true,(330097/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[5],⟨areaIndex (0,1,3),false,(349149/500000)⟩⟩, .regular ⟨.polynomial 14,[25],⟨areaIndex (0,3,4),false,(631783/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (0,1,4),false,(66357/100000)⟩⟩, .regular ⟨.polynomial 15,[26],⟨areaIndex (1,3,4),false,(629213/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4],⟨areaIndex (3,4,9),false,(13751/25000)⟩⟩, .regular ⟨.polynomial 17,[6],⟨areaIndex (3,4,5),false,(530817/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(530817/1000000)⟩, ⟨areaIndex (3,4,9),false,(13751/25000)⟩, ⟨areaIndex (1,3,4),false,(629213/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(66357/100000)⟩, ⟨areaIndex (0,3,4),false,(631783/1000000)⟩, ⟨areaIndex (0,1,3),false,(349149/500000)⟩,
   ⟨areaIndex (4,5,9),true,(330097/1000000)⟩, ⟨areaIndex (3,5,9),true,(8733/25000)⟩, ⟨areaIndex (1,4,5),true,(175027/500000)⟩,
   ⟨areaIndex (1,3,4),true,(33643/100000)⟩, ⟨areaIndex (0,3,9),true,(352593/1000000)⟩, ⟨areaIndex (0,3,4),true,(150851/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.support 19 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [24, 136] ⟨areaIndex (1,5,9),true,(177/1000)⟩, .support 37 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [24, 37] ⟨areaIndex (1,8,9),true,(85817/500000)⟩,
   .support 38 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [23, 45] ⟨areaIndex (1,3,9),true,(7687/62500)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[8, 195, 206, 38, 200, 20, 175],⟨areaIndex (5,7,8),true,(102463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[9, 196, 207, 39, 200, 3, 140],⟨areaIndex (5,7,9),false,(405059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[8, 193, 204, 45, 10, 7],⟨areaIndex (1,3,8),false,(581193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,9, false⟩,[9, 194, 205, 46, 210, 201, 24],⟨areaIndex (2,8,9),true,(46789/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[10, 195, 206, 47, 203, 6, 144],⟨areaIndex (5,8,9),false,(394797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[11, 196, 207, 48, 23, 194, 172],⟨areaIndex (7,8,9),true,(51657/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 185, 22, 201, 204, 191, 27],⟨areaIndex (2,7,9),true,(46653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 180, 42, 202, 219, 29, 207],⟨areaIndex (0,5,7),true,(47597/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[11, 178, 183, 186, 41, 40, 220],⟨areaIndex (0,1,8),true,(189887/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(189887/1000000)⟩, ⟨areaIndex (0,5,7),true,(47597/500000)⟩, ⟨areaIndex (2,7,9),true,(46653/500000)⟩,
   ⟨areaIndex (7,8,9),true,(51657/500000)⟩, ⟨areaIndex (5,8,9),false,(394797/1000000)⟩, ⟨areaIndex (2,8,9),true,(46789/500000)⟩,
   ⟨areaIndex (1,3,8),false,(581193/1000000)⟩, ⟨areaIndex (5,7,9),false,(405059/1000000)⟩, ⟨areaIndex (5,7,8),true,(102463/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(7687/62500)⟩, ⟨areaIndex (1,8,9),true,(85817/500000)⟩, ⟨areaIndex (1,5,9),true,(177/1000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[12, 179, 184, 187, 40, 39, 217],⟨areaIndex (0,2,8),true,(189887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[13, 180, 185, 188, 216, 39, 2],⟨areaIndex (0,7,8),true,(132693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[14, 181, 186, 189, 24, 39, 210],⟨areaIndex (0,8,9),true,(186489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[15, 182, 187, 190, 16, 151],⟨areaIndex (3,8,9),false,(97373/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[17, 180, 185, 192, 46, 45, 224],⟨areaIndex (0,1,7),true,(186501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[18, 181, 186, 193, 45, 44, 221],⟨areaIndex (0,2,7),true,(186501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[19, 182, 187, 194, 42, 26, 17],⟨areaIndex (1,5,7),true,(31113/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[20, 183, 188, 195, 42, 207, 17],⟨areaIndex (1,7,8),true,(146343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[21, 184, 189, 196, 42, 201, 13],⟨areaIndex (2,7,8),true,(65381/500000)⟩⟩, .regular ⟨.polynomial 21,[4, 224, 213],⟨areaIndex (0,1,3),true,(372501/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 221, 210],⟨areaIndex (0,1,4),true,(375887/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 226, 207],⟨areaIndex (0,2,3),true,(372501/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(372501/1000000)⟩, ⟨areaIndex (0,1,4),true,(375887/1000000)⟩, ⟨areaIndex (0,1,3),true,(372501/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(65381/500000)⟩, ⟨areaIndex (1,7,8),true,(146343/1000000)⟩, ⟨areaIndex (1,5,7),true,(31113/125000)⟩,
   ⟨areaIndex (0,2,7),true,(186501/1000000)⟩, ⟨areaIndex (0,1,7),true,(186501/1000000)⟩, ⟨areaIndex (3,8,9),false,(97373/200000)⟩,
   ⟨areaIndex (0,8,9),true,(186489/1000000)⟩, ⟨areaIndex (0,7,8),true,(132693/1000000)⟩, ⟨areaIndex (0,2,8),true,(189887/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 24,[11, 223, 205],⟨areaIndex (0,2,4),true,(375887/1000000)⟩⟩, .regular ⟨.polynomial 25,[224, 11, 190],⟨areaIndex (0,4,7),true,(318693/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[225, 11, 189],⟨areaIndex (0,4,9),true,(372489/1000000)⟩⟩, .regular ⟨.polynomial 39,[219, 8, 200],⟨areaIndex (1,3,5),true,(54363/125000)⟩⟩,
   .regular ⟨.polynomial 27,[220, 8, 198],⟨areaIndex (1,3,8),true,(332343/1000000)⟩⟩, .regular ⟨.polynomial 28,[213, 8, 199],⟨areaIndex (2,3,8),true,(158381/500000)⟩⟩,
   .regular ⟨.polynomial 29,[200, 199, 21],⟨areaIndex (3,8,9),true,(144657/500000)⟩⟩, .regular ⟨.polynomial 40,[198, 196, 27],⟨areaIndex (4,5,7),true,(288463/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[229, 39, 228, 204, 24],⟨areaIndex (0,3,5),true,(52097/500000)⟩⟩, .regular ⟨.polynomial 42,[213, 197, 23, 39, 28],⟨areaIndex (2,4,9),true,(9739/100000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 233, 206, 11, 5, 235, 38],⟨areaIndex (1,5,8),true,(10517/62500)⟩⟩, .regular ⟨.polynomial 31,[207, 8, 4, 236, 42, 234, 39],⟨areaIndex (5,8,9),true,(148839/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(148839/1000000)⟩, ⟨areaIndex (1,5,8),true,(10517/62500)⟩, ⟨areaIndex (2,4,9),true,(9739/100000)⟩,
   ⟨areaIndex (0,3,5),true,(52097/500000)⟩, ⟨areaIndex (4,5,7),true,(288463/1000000)⟩, ⟨areaIndex (3,8,9),true,(144657/500000)⟩,
   ⟨areaIndex (2,3,8),true,(158381/500000)⟩, ⟨areaIndex (1,3,8),true,(332343/1000000)⟩, ⟨areaIndex (1,3,5),true,(54363/125000)⟩,
   ⟨areaIndex (0,4,9),true,(372489/1000000)⟩, ⟨areaIndex (0,4,7),true,(318693/1000000)⟩, ⟨areaIndex (0,2,4),true,(375887/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 32,[10, 33, 200, 14, 9, 228, 38],⟨areaIndex (0,7,9),true,(172407/1000000)⟩⟩, .regular ⟨.polynomial 41,[5, 34, 201, 9, 43, 229, 39],⟨areaIndex (5,7,9),true,(33891/200000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 202, 37, 214, 35, 6, 174],⟨areaIndex (1,4,7),true,(38421/250000)⟩⟩, .regular ⟨.polynomial 33,[6, 202, 211, 12, 236, 213, 176],⟨areaIndex (0,3,8),true,(116909/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 239, 215],⟨areaIndex (0,3,4),true,(302909/1000000)⟩⟩, .regular ⟨.polynomial 35,[244, 4, 210],⟨areaIndex (0,3,9),true,(358407/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[234, 3, 218],⟨areaIndex (1,3,4),true,(84921/250000)⟩⟩, .regular ⟨.polynomial 12,[231, 8, 210],⟨areaIndex (1,4,5),true,(11071/31250)⟩⟩,
   .regular ⟨.polynomial 13,[217, 213, 6],⟨areaIndex (3,5,9),true,(71091/200000)⟩⟩, .regular ⟨.polynomial 36,[212, 208, 9],⟨areaIndex (4,5,9),true,(334839/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[5],⟨areaIndex (0,1,3),false,(697091/1000000)⟩⟩, .regular ⟨.polynomial 14,[25],⟨areaIndex (0,3,4),false,(627499/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(627499/1000000)⟩, ⟨areaIndex (0,1,3),false,(697091/1000000)⟩, ⟨areaIndex (4,5,9),true,(334839/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(71091/200000)⟩, ⟨areaIndex (1,4,5),true,(11071/31250)⟩, ⟨areaIndex (1,3,4),true,(84921/250000)⟩,
   ⟨areaIndex (0,3,9),true,(358407/1000000)⟩, ⟨areaIndex (0,3,4),true,(302909/1000000)⟩, ⟨areaIndex (0,3,8),true,(116909/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(38421/250000)⟩, ⟨areaIndex (5,7,9),true,(33891/200000)⟩, ⟨areaIndex (0,7,9),true,(172407/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 15,[5],⟨areaIndex (0,1,4),false,(165079/250000)⟩⟩, .regular ⟨.polynomial 15,[26],⟨areaIndex (1,3,4),false,(624113/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4],⟨areaIndex (3,4,9),false,(272649/500000)⟩⟩, .regular ⟨.polynomial 17,[6],⟨areaIndex (3,4,5),false,(262341/500000)⟩⟩,
   .support 19 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [24, 188] ⟨areaIndex (1,5,9),true,(11209/62500)⟩, .support 37 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [24, 37] ⟨areaIndex (1,8,9),true,(87087/500000)⟩,
   .support 38 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [23, 48] ⟨areaIndex (1,3,9),true,(124947/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[8, 247, 258, 38, 252, 20, 227],⟨areaIndex (5,7,8),true,(51521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[9, 248, 259, 39, 252, 3, 192],⟨areaIndex (5,7,9),false,(202203/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[8, 245, 256, 45, 10, 7],⟨areaIndex (1,3,8),false,(288963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,9, false⟩,[9, 246, 257, 46, 262, 253, 24],⟨areaIndex (2,8,9),true,(47131/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[10, 247, 258, 47, 255, 6, 196],⟨areaIndex (5,8,9),false,(7869/20000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(7869/20000)⟩, ⟨areaIndex (2,8,9),true,(47131/500000)⟩, ⟨areaIndex (1,3,8),false,(288963/500000)⟩,
   ⟨areaIndex (5,7,9),false,(202203/500000)⟩, ⟨areaIndex (5,7,8),true,(51521/500000)⟩, ⟨areaIndex (1,3,9),true,(124947/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(87087/500000)⟩, ⟨areaIndex (1,5,9),true,(11209/62500)⟩, ⟨areaIndex (3,4,5),false,(262341/500000)⟩,
   ⟨areaIndex (3,4,9),false,(272649/500000)⟩, ⟨areaIndex (1,3,4),false,(624113/1000000)⟩, ⟨areaIndex (0,1,4),false,(165079/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[11, 248, 259, 48, 23, 246, 224],⟨areaIndex (7,8,9),true,(104183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 237, 22, 253, 256, 243, 27],⟨areaIndex (2,7,9),true,(46827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 232, 42, 254, 271, 29, 259],⟨areaIndex (0,5,7),true,(47917/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[11, 230, 235, 238, 41, 40, 272],⟨areaIndex (0,1,8),true,(192683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[12, 231, 236, 239, 40, 39, 269],⟨areaIndex (0,2,8),true,(192683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[13, 232, 237, 240, 268, 39, 2],⟨areaIndex (0,7,8),true,(66753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[14, 233, 238, 241, 24, 39, 262],⟨areaIndex (0,8,9),true,(94791/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[15, 234, 239, 242, 16, 203],⟨areaIndex (3,8,9),false,(30293/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[17, 232, 237, 244, 46, 45, 276],⟨areaIndex (0,1,7),true,(94457/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[18, 233, 238, 245, 45, 44, 273],⟨areaIndex (0,2,7),true,(94457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[19, 234, 239, 246, 42, 26, 17],⟨areaIndex (1,5,7),true,(252763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[20, 235, 240, 247, 42, 259, 17],⟨areaIndex (1,7,8),true,(147663/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(147663/1000000)⟩, ⟨areaIndex (1,5,7),true,(252763/1000000)⟩, ⟨areaIndex (0,2,7),true,(94457/500000)⟩,
   ⟨areaIndex (0,1,7),true,(94457/500000)⟩, ⟨areaIndex (3,8,9),false,(30293/62500)⟩, ⟨areaIndex (0,8,9),true,(94791/500000)⟩,
   ⟨areaIndex (0,7,8),true,(66753/500000)⟩, ⟨areaIndex (0,2,8),true,(192683/1000000)⟩, ⟨areaIndex (0,1,8),true,(192683/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(47917/500000)⟩, ⟨areaIndex (2,7,9),true,(46827/500000)⟩, ⟨areaIndex (7,8,9),true,(104183/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[21, 236, 241, 248, 42, 253, 13],⟨areaIndex (2,7,8),true,(131377/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 276, 265],⟨areaIndex (0,1,3),true,(187457/500000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 273, 262],⟨areaIndex (0,1,4),true,(378683/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 278, 259],⟨areaIndex (0,2,3),true,(187457/500000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 275, 257],⟨areaIndex (0,2,4),true,(378683/1000000)⟩⟩, .regular ⟨.polynomial 25,[276, 11, 242],⟨areaIndex (0,4,7),true,(159753/500000)⟩⟩,
   .regular ⟨.polynomial 26,[277, 11, 241],⟨areaIndex (0,4,9),true,(187791/500000)⟩⟩, .regular ⟨.polynomial 39,[271, 8, 252],⟨areaIndex (1,3,5),true,(438763/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[272, 8, 250],⟨areaIndex (1,3,8),true,(333663/1000000)⟩⟩, .regular ⟨.polynomial 28,[265, 8, 251],⟨areaIndex (2,3,8),true,(317377/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[252, 251, 21],⟨areaIndex (3,8,9),true,(290183/1000000)⟩⟩, .regular ⟨.polynomial 40,[250, 248, 27],⟨areaIndex (4,5,7),true,(144521/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(144521/500000)⟩, ⟨areaIndex (3,8,9),true,(290183/1000000)⟩, ⟨areaIndex (2,3,8),true,(317377/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(333663/1000000)⟩, ⟨areaIndex (1,3,5),true,(438763/1000000)⟩, ⟨areaIndex (0,4,9),true,(187791/500000)⟩,
   ⟨areaIndex (0,4,7),true,(159753/500000)⟩, ⟨areaIndex (0,2,4),true,(378683/1000000)⟩, ⟨areaIndex (0,2,3),true,(187457/500000)⟩,
   ⟨areaIndex (0,1,4),true,(378683/1000000)⟩, ⟨areaIndex (0,1,3),true,(187457/500000)⟩, ⟨areaIndex (2,7,8),true,(131377/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 45,[281, 39, 280, 256, 24],⟨areaIndex (0,3,5),true,(106001/1000000)⟩⟩, .regular ⟨.polynomial 42,[265, 249, 23, 39, 28],⟨areaIndex (2,4,9),true,(9893/100000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 285, 258, 11, 5, 287, 38],⟨areaIndex (1,5,8),true,(85301/500000)⟩⟩, .regular ⟨.polynomial 31,[259, 8, 4, 288, 42, 286, 39],⟨areaIndex (5,8,9),true,(18919/125000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 33, 252, 14, 9, 280, 38],⟨areaIndex (0,7,9),true,(175797/1000000)⟩⟩, .regular ⟨.polynomial 41,[5, 34, 253, 9, 43, 281, 39],⟨areaIndex (5,7,9),true,(173141/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 254, 37, 266, 35, 6, 226],⟨areaIndex (1,4,7),true,(155703/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 254, 263, 12, 288, 265, 228],⟨areaIndex (0,3,8),true,(117667/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 291, 267],⟨areaIndex (0,3,4),true,(303667/1000000)⟩⟩, .regular ⟨.polynomial 35,[296, 4, 262],⟨areaIndex (0,3,9),true,(361797/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[286, 3, 270],⟨areaIndex (1,3,4),true,(341703/1000000)⟩⟩, .regular ⟨.polynomial 12,[283, 8, 262],⟨areaIndex (1,4,5),true,(178301/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(178301/500000)⟩, ⟨areaIndex (1,3,4),true,(341703/1000000)⟩, ⟨areaIndex (0,3,9),true,(361797/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(303667/1000000)⟩, ⟨areaIndex (0,3,8),true,(117667/1000000)⟩, ⟨areaIndex (1,4,7),true,(155703/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(173141/1000000)⟩, ⟨areaIndex (0,7,9),true,(175797/1000000)⟩, ⟨areaIndex (5,8,9),true,(18919/125000)⟩,
   ⟨areaIndex (1,5,8),true,(85301/500000)⟩, ⟨areaIndex (2,4,9),true,(9893/100000)⟩, ⟨areaIndex (0,3,5),true,(106001/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 13,[269, 265, 6],⟨areaIndex (3,5,9),true,(359141/1000000)⟩⟩, .regular ⟨.polynomial 36,[264, 260, 9],⟨areaIndex (4,5,9),true,(42169/125000)⟩⟩,
   .regular ⟨.polynomial 14,[5],⟨areaIndex (0,1,3),false,(696333/1000000)⟩⟩, .regular ⟨.polynomial 14,[25],⟨areaIndex (0,3,4),false,(312543/500000)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (0,1,4),false,(658297/1000000)⟩⟩, .regular ⟨.polynomial 15,[26],⟨areaIndex (1,3,4),false,(621317/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4],⟨areaIndex (3,4,9),false,(108557/200000)⟩⟩, .regular ⟨.polynomial 17,[6],⟨areaIndex (3,4,5),false,(130249/250000)⟩⟩,
   .support 19 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [24, 240] ⟨areaIndex (1,5,9),true,(22617/125000)⟩, .support 37 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [24, 37] ⟨areaIndex (1,8,9),true,(21947/125000)⟩,
   .support 38 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [23, 48] ⟨areaIndex (1,3,9),true,(126249/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[8, 299, 310, 38, 304, 20, 279],⟨areaIndex (5,7,8),true,(25841/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(25841/250000)⟩, ⟨areaIndex (1,3,9),true,(126249/1000000)⟩, ⟨areaIndex (1,8,9),true,(21947/125000)⟩,
   ⟨areaIndex (1,5,9),true,(22617/125000)⟩, ⟨areaIndex (3,4,5),false,(130249/250000)⟩, ⟨areaIndex (3,4,9),false,(108557/200000)⟩,
   ⟨areaIndex (1,3,4),false,(621317/1000000)⟩, ⟨areaIndex (0,1,4),false,(658297/1000000)⟩, ⟨areaIndex (0,3,4),false,(312543/500000)⟩,
   ⟨areaIndex (0,1,3),false,(696333/1000000)⟩, ⟨areaIndex (4,5,9),true,(42169/125000)⟩, ⟨areaIndex (3,5,9),true,(359141/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[9, 300, 311, 39, 304, 3, 244],⟨areaIndex (5,7,9),false,(20199/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[8, 297, 308, 45, 10, 7],⟨areaIndex (1,3,8),false,(576003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,9, false⟩,[9, 298, 309, 46, 314, 305, 24],⟨areaIndex (2,8,9),true,(18947/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[10, 299, 310, 47, 307, 6, 248],⟨areaIndex (5,8,9),false,(98147/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[11, 300, 311, 48, 23, 298, 276],⟨areaIndex (7,8,9),true,(104697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 289, 22, 305, 308, 295, 27],⟨areaIndex (2,7,9),true,(93887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 284, 42, 306, 323, 29, 311],⟨areaIndex (0,5,7),true,(24083/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[11, 282, 287, 290, 41, 40, 324],⟨areaIndex (0,1,8),true,(97159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[12, 283, 288, 291, 40, 39, 321],⟨areaIndex (0,2,8),true,(97159/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[13, 284, 289, 292, 320, 39, 2],⟨areaIndex (0,7,8),true,(134027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[14, 285, 290, 293, 24, 39, 314],⟨areaIndex (0,8,9),true,(191423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[15, 286, 291, 294, 16, 255],⟨areaIndex (3,8,9),false,(60427/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(60427/125000)⟩, ⟨areaIndex (0,8,9),true,(191423/1000000)⟩, ⟨areaIndex (0,7,8),true,(134027/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(97159/500000)⟩, ⟨areaIndex (0,1,8),true,(97159/500000)⟩, ⟨areaIndex (0,5,7),true,(24083/250000)⟩,
   ⟨areaIndex (2,7,9),true,(93887/1000000)⟩, ⟨areaIndex (7,8,9),true,(104697/1000000)⟩, ⟨areaIndex (5,8,9),false,(98147/250000)⟩,
   ⟨areaIndex (2,8,9),true,(18947/200000)⟩, ⟨areaIndex (1,3,8),false,(576003/1000000)⟩, ⟨areaIndex (5,7,9),false,(20199/50000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[17, 284, 289, 296, 46, 45, 328],⟨areaIndex (0,1,7),true,(190251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[18, 285, 290, 297, 45, 44, 325],⟨areaIndex (0,2,7),true,(190251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[19, 286, 291, 298, 42, 26, 17],⟨areaIndex (1,5,7),true,(25521/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[20, 287, 292, 299, 42, 311, 17],⟨areaIndex (1,7,8),true,(148383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[21, 288, 293, 300, 42, 305, 13],⟨areaIndex (2,7,8),true,(131741/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 328, 317],⟨areaIndex (0,1,3),true,(376251/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 325, 314],⟨areaIndex (0,1,4),true,(190159/500000)⟩⟩, .regular ⟨.polynomial 23,[5, 330, 311],⟨areaIndex (0,2,3),true,(376251/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 327, 309],⟨areaIndex (0,2,4),true,(190159/500000)⟩⟩, .regular ⟨.polynomial 25,[328, 11, 294],⟨areaIndex (0,4,7),true,(320027/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[329, 11, 293],⟨areaIndex (0,4,9),true,(377423/1000000)⟩⟩, .regular ⟨.polynomial 39,[323, 8, 304],⟨areaIndex (1,3,5),true,(44121/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(44121/100000)⟩, ⟨areaIndex (0,4,9),true,(377423/1000000)⟩, ⟨areaIndex (0,4,7),true,(320027/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(190159/500000)⟩, ⟨areaIndex (0,2,3),true,(376251/1000000)⟩, ⟨areaIndex (0,1,4),true,(190159/500000)⟩,
   ⟨areaIndex (0,1,3),true,(376251/1000000)⟩, ⟨areaIndex (2,7,8),true,(131741/1000000)⟩, ⟨areaIndex (1,7,8),true,(148383/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(25521/100000)⟩, ⟨areaIndex (0,2,7),true,(190251/1000000)⟩, ⟨areaIndex (0,1,7),true,(190251/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 27,[324, 8, 302],⟨areaIndex (1,3,8),true,(334383/1000000)⟩⟩, .regular ⟨.polynomial 28,[317, 8, 303],⟨areaIndex (2,3,8),true,(317741/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[304, 303, 21],⟨areaIndex (3,8,9),true,(290697/1000000)⟩⟩, .regular ⟨.polynomial 40,[302, 300, 27],⟨areaIndex (4,5,7),true,(72341/250000)⟩⟩,
   .regular ⟨.polynomial 45,[333, 39, 332, 308, 24],⟨areaIndex (0,3,5),true,(107107/1000000)⟩⟩, .regular ⟨.polynomial 42,[317, 301, 23, 39, 28],⟨areaIndex (2,4,9),true,(99811/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 337, 310, 11, 5, 339, 38],⟨areaIndex (1,5,8),true,(6879/40000)⟩⟩, .regular ⟨.polynomial 31,[311, 8, 4, 340, 42, 338, 39],⟨areaIndex (5,8,9),true,(30567/200000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 33, 304, 14, 9, 332, 38],⟨areaIndex (0,7,9),true,(177839/1000000)⟩⟩, .regular ⟨.polynomial 41,[5, 34, 305, 9, 43, 333, 39],⟨areaIndex (5,7,9),true,(87667/500000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 306, 37, 318, 35, 6, 278],⟨areaIndex (1,4,7),true,(157021/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 306, 315, 12, 340, 317, 280],⟨areaIndex (0,3,8),true,(118123/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(118123/1000000)⟩, ⟨areaIndex (1,4,7),true,(157021/1000000)⟩, ⟨areaIndex (5,7,9),true,(87667/500000)⟩,
   ⟨areaIndex (0,7,9),true,(177839/1000000)⟩, ⟨areaIndex (5,8,9),true,(30567/200000)⟩, ⟨areaIndex (1,5,8),true,(6879/40000)⟩,
   ⟨areaIndex (2,4,9),true,(99811/1000000)⟩, ⟨areaIndex (0,3,5),true,(107107/1000000)⟩, ⟨areaIndex (4,5,7),true,(72341/250000)⟩,
   ⟨areaIndex (3,8,9),true,(290697/1000000)⟩, ⟨areaIndex (2,3,8),true,(317741/1000000)⟩, ⟨areaIndex (1,3,8),true,(334383/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 10,[0, 343, 319],⟨areaIndex (0,3,4),true,(304123/1000000)⟩⟩, .regular ⟨.polynomial 35,[348, 4, 314],⟨areaIndex (0,3,9),true,(363839/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[338, 3, 322],⟨areaIndex (1,3,4),true,(343021/1000000)⟩⟩, .regular ⟨.polynomial 12,[335, 8, 314],⟨areaIndex (1,4,5),true,(14319/40000)⟩⟩,
   .regular ⟨.polynomial 13,[321, 317, 6],⟨areaIndex (3,5,9),true,(180667/500000)⟩⟩, .regular ⟨.polynomial 36,[316, 312, 9],⟨areaIndex (4,5,9),true,(67767/200000)⟩⟩,
   .regular ⟨.polynomial 14,[5],⟨areaIndex (0,1,3),false,(695877/1000000)⟩⟩, .regular ⟨.polynomial 14,[25],⟨areaIndex (0,3,4),false,(623749/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (0,1,4),false,(656979/1000000)⟩⟩, .regular ⟨.polynomial 15,[26],⟨areaIndex (1,3,4),false,(309841/500000)⟩⟩,
   .regular ⟨.polynomial 16,[4],⟨areaIndex (3,4,9),false,(270651/500000)⟩⟩, .regular ⟨.polynomial 17,[6],⟨areaIndex (3,4,5),false,(518803/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(518803/1000000)⟩, ⟨areaIndex (3,4,9),false,(270651/500000)⟩, ⟨areaIndex (1,3,4),false,(309841/500000)⟩,
   ⟨areaIndex (0,1,4),false,(656979/1000000)⟩, ⟨areaIndex (0,3,4),false,(623749/1000000)⟩, ⟨areaIndex (0,1,3),false,(695877/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(67767/200000)⟩, ⟨areaIndex (3,5,9),true,(180667/500000)⟩, ⟨areaIndex (1,4,5),true,(14319/40000)⟩,
   ⟨areaIndex (1,3,4),true,(343021/1000000)⟩, ⟨areaIndex (0,3,9),true,(363839/1000000)⟩, ⟨areaIndex (0,3,4),true,(304123/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.support 19 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [24, 292] ⟨areaIndex (1,5,9),true,(36389/200000)⟩, .support 37 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [24, 37] ⟨areaIndex (1,8,9),true,(176371/1000000)⟩,
   .support 38 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [23, 48] ⟨areaIndex (1,3,9),true,(127019/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[8, 351, 362, 38, 356, 20, 331],⟨areaIndex (5,7,8),true,(51777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[9, 352, 363, 39, 356, 3, 296],⟨areaIndex (5,7,9),false,(100929/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[8, 349, 360, 45, 10, 7],⟨areaIndex (1,3,8),false,(114967/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,9, false⟩,[9, 350, 361, 46, 366, 357, 24],⟨areaIndex (2,8,9),true,(47507/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[10, 351, 362, 47, 359, 6, 300],⟨areaIndex (5,8,9),false,(392027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[11, 352, 363, 48, 23, 350, 328],⟨areaIndex (7,8,9),true,(105009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 341, 22, 357, 360, 347, 27],⟨areaIndex (2,7,9),true,(47011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 336, 42, 358, 375, 29, 363],⟨areaIndex (0,5,7),true,(96641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[11, 334, 339, 342, 41, 40, 376],⟨areaIndex (0,1,8),true,(195279/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(195279/1000000)⟩, ⟨areaIndex (0,5,7),true,(96641/1000000)⟩, ⟨areaIndex (2,7,9),true,(47011/500000)⟩,
   ⟨areaIndex (7,8,9),true,(105009/1000000)⟩, ⟨areaIndex (5,8,9),false,(392027/1000000)⟩, ⟨areaIndex (2,8,9),true,(47507/500000)⟩,
   ⟨areaIndex (1,3,8),false,(114967/200000)⟩, ⟨areaIndex (5,7,9),false,(100929/250000)⟩, ⟨areaIndex (5,7,8),true,(51777/500000)⟩,
   ⟨areaIndex (1,3,9),true,(127019/1000000)⟩, ⟨areaIndex (1,8,9),true,(176371/1000000)⟩, ⟨areaIndex (1,5,9),true,(36389/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[12, 335, 340, 343, 40, 39, 373],⟨areaIndex (0,2,8),true,(195279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[13, 336, 341, 344, 372, 39, 2],⟨areaIndex (0,7,8),true,(134349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[14, 337, 342, 345, 24, 39, 366],⟨areaIndex (0,8,9),true,(38507/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[15, 338, 343, 346, 16, 307],⟨areaIndex (3,8,9),false,(120663/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[17, 336, 341, 348, 46, 45, 380],⟨areaIndex (0,1,7),true,(47757/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[18, 337, 342, 349, 45, 44, 377],⟨areaIndex (0,2,7),true,(47757/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[19, 338, 343, 350, 42, 26, 17],⟨areaIndex (1,5,7),true,(64183/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[20, 339, 344, 351, 42, 363, 17],⟨areaIndex (1,7,8),true,(29759/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[21, 340, 345, 352, 42, 357, 13],⟨areaIndex (2,7,8),true,(65979/500000)⟩⟩, .regular ⟨.polynomial 21,[4, 380, 369],⟨areaIndex (0,1,3),true,(94257/250000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 377, 366],⟨areaIndex (0,1,4),true,(381279/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 382, 363],⟨areaIndex (0,2,3),true,(94257/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(94257/250000)⟩, ⟨areaIndex (0,1,4),true,(381279/1000000)⟩, ⟨areaIndex (0,1,3),true,(94257/250000)⟩,
   ⟨areaIndex (2,7,8),true,(65979/500000)⟩, ⟨areaIndex (1,7,8),true,(29759/200000)⟩, ⟨areaIndex (1,5,7),true,(64183/250000)⟩,
   ⟨areaIndex (0,2,7),true,(47757/250000)⟩, ⟨areaIndex (0,1,7),true,(47757/250000)⟩, ⟨areaIndex (3,8,9),false,(120663/250000)⟩,
   ⟨areaIndex (0,8,9),true,(38507/200000)⟩, ⟨areaIndex (0,7,8),true,(134349/1000000)⟩, ⟨areaIndex (0,2,8),true,(195279/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 24,[11, 379, 361],⟨areaIndex (0,2,4),true,(381279/1000000)⟩⟩, .regular ⟨.polynomial 25,[380, 11, 346],⟨areaIndex (0,4,7),true,(320349/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[381, 11, 345],⟨areaIndex (0,4,9),true,(75707/200000)⟩⟩, .regular ⟨.polynomial 39,[375, 8, 356],⟨areaIndex (1,3,5),true,(110683/250000)⟩⟩,
   .regular ⟨.polynomial 27,[376, 8, 354],⟨areaIndex (1,3,8),true,(66959/200000)⟩⟩, .regular ⟨.polynomial 28,[369, 8, 355],⟨areaIndex (2,3,8),true,(158979/500000)⟩⟩,
   .regular ⟨.polynomial 29,[356, 355, 21],⟨areaIndex (3,8,9),true,(291009/1000000)⟩⟩, .regular ⟨.polynomial 40,[354, 352, 27],⟨areaIndex (4,5,7),true,(144777/500000)⟩⟩,
   .regular ⟨.polynomial 45,[385, 39, 384, 360, 24],⟨areaIndex (0,3,5),true,(5389/50000)⟩⟩, .regular ⟨.polynomial 42,[369, 353, 23, 39, 28],⟨areaIndex (2,4,9),true,(20067/200000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 389, 362, 11, 5, 391, 38],⟨areaIndex (1,5,8),true,(21597/125000)⟩⟩, .regular ⟨.polynomial 31,[363, 8, 4, 392, 42, 390, 39],⟨areaIndex (5,8,9),true,(76851/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(76851/500000)⟩, ⟨areaIndex (1,5,8),true,(21597/125000)⟩, ⟨areaIndex (2,4,9),true,(20067/200000)⟩,
   ⟨areaIndex (0,3,5),true,(5389/50000)⟩, ⟨areaIndex (4,5,7),true,(144777/500000)⟩, ⟨areaIndex (3,8,9),true,(291009/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(158979/500000)⟩, ⟨areaIndex (1,3,8),true,(66959/200000)⟩, ⟨areaIndex (1,3,5),true,(110683/250000)⟩,
   ⟨areaIndex (0,4,9),true,(75707/200000)⟩, ⟨areaIndex (0,4,7),true,(320349/1000000)⟩, ⟨areaIndex (0,2,4),true,(381279/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 32,[10, 33, 356, 14, 9, 384, 38],⟨areaIndex (0,7,9),true,(35811/200000)⟩⟩, .regular ⟨.polynomial 41,[5, 34, 357, 9, 43, 385, 39],⟨areaIndex (5,7,9),true,(88323/500000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 358, 37, 370, 35, 6, 330],⟨areaIndex (1,4,7),true,(157823/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 358, 367, 12, 392, 369, 332],⟨areaIndex (0,3,8),true,(118399/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 395, 371],⟨areaIndex (0,3,4),true,(304399/1000000)⟩⟩, .regular ⟨.polynomial 35,[400, 4, 366],⟨areaIndex (0,3,9),true,(73011/200000)⟩⟩,
   .regular ⟨.polynomial 44,[390, 3, 374],⟨areaIndex (1,3,4),true,(343823/1000000)⟩⟩, .regular ⟨.polynomial 12,[387, 8, 366],⟨areaIndex (1,4,5),true,(44847/125000)⟩⟩,
   .regular ⟨.polynomial 13,[373, 369, 6],⟨areaIndex (3,5,9),true,(181323/500000)⟩⟩, .regular ⟨.polynomial 36,[368, 364, 9],⟨areaIndex (4,5,9),true,(169851/500000)⟩⟩,
   .regular ⟨.polynomial 14,[5],⟨areaIndex (0,1,3),false,(695601/1000000)⟩⟩, .regular ⟨.polynomial 14,[25],⟨areaIndex (0,3,4),false,(155743/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(155743/250000)⟩, ⟨areaIndex (0,1,3),false,(695601/1000000)⟩, ⟨areaIndex (4,5,9),true,(169851/500000)⟩,
   ⟨areaIndex (3,5,9),true,(181323/500000)⟩, ⟨areaIndex (1,4,5),true,(44847/125000)⟩, ⟨areaIndex (1,3,4),true,(343823/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(73011/200000)⟩, ⟨areaIndex (0,3,4),true,(304399/1000000)⟩, ⟨areaIndex (0,3,8),true,(118399/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(157823/1000000)⟩, ⟨areaIndex (5,7,9),true,(88323/500000)⟩, ⟨areaIndex (0,7,9),true,(35811/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 15,[5],⟨areaIndex (0,1,4),false,(656177/1000000)⟩⟩, .regular ⟨.polynomial 15,[26],⟨areaIndex (1,3,4),false,(618721/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4],⟨areaIndex (3,4,9),false,(108087/200000)⟩⟩, .regular ⟨.polynomial 17,[6],⟨areaIndex (3,4,5),false,(517491/1000000)⟩⟩,
   .support 19 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [24, 344] ⟨areaIndex (1,5,9),true,(182573/1000000)⟩, .support 37 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [24, 37] ⟨areaIndex (1,8,9),true,(88419/500000)⟩,
   .support 38 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [23, 48] ⟨areaIndex (1,3,9),true,(127487/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[8, 403, 414, 38, 408, 20, 383],⟨areaIndex (5,7,8),true,(20733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[9, 404, 415, 39, 408, 3, 348],⟨areaIndex (5,7,9),false,(403553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[8, 401, 412, 45, 10, 7],⟨areaIndex (1,3,8),false,(287067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,9, false⟩,[9, 402, 413, 46, 418, 409, 24],⟨areaIndex (2,8,9),true,(47591/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[10, 403, 414, 47, 411, 6, 352],⟨areaIndex (5,8,9),false,(195841/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(195841/500000)⟩, ⟨areaIndex (2,8,9),true,(47591/500000)⟩, ⟨areaIndex (1,3,8),false,(287067/500000)⟩,
   ⟨areaIndex (5,7,9),false,(403553/1000000)⟩, ⟨areaIndex (5,7,8),true,(20733/200000)⟩, ⟨areaIndex (1,3,9),true,(127487/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(88419/500000)⟩, ⟨areaIndex (1,5,9),true,(182573/1000000)⟩, ⟨areaIndex (3,4,5),false,(517491/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(108087/200000)⟩, ⟨areaIndex (1,3,4),false,(618721/1000000)⟩, ⟨areaIndex (0,1,4),false,(656177/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[11, 404, 415, 48, 23, 402, 380],⟨areaIndex (7,8,9),true,(26299/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 393, 22, 409, 412, 399, 27],⟨areaIndex (2,7,9),true,(47051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 388, 42, 410, 427, 29, 415],⟨areaIndex (0,5,7),true,(9683/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[11, 386, 391, 394, 41, 40, 428],⟨areaIndex (0,1,8),true,(195851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[12, 387, 392, 395, 40, 39, 425],⟨areaIndex (0,2,8),true,(195851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[13, 388, 393, 396, 424, 39, 2],⟨areaIndex (0,7,8),true,(26909/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[14, 389, 394, 397, 24, 39, 418],⟨areaIndex (0,8,9),true,(96603/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[15, 390, 395, 398, 16, 359],⟨areaIndex (3,8,9),false,(120549/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[17, 388, 393, 400, 46, 45, 432],⟨areaIndex (0,1,7),true,(47871/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[18, 389, 394, 401, 45, 44, 429],⟨areaIndex (0,2,7),true,(47871/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[19, 390, 395, 402, 42, 26, 17],⟨areaIndex (1,5,7),true,(257663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[20, 391, 396, 403, 42, 415, 17],⟨areaIndex (1,7,8),true,(37259/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(37259/250000)⟩, ⟨areaIndex (1,5,7),true,(257663/1000000)⟩, ⟨areaIndex (0,2,7),true,(47871/250000)⟩,
   ⟨areaIndex (0,1,7),true,(47871/250000)⟩, ⟨areaIndex (3,8,9),false,(120549/250000)⟩, ⟨areaIndex (0,8,9),true,(96603/500000)⟩,
   ⟨areaIndex (0,7,8),true,(26909/200000)⟩, ⟨areaIndex (0,2,8),true,(195851/1000000)⟩, ⟨areaIndex (0,1,8),true,(195851/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(9683/100000)⟩, ⟨areaIndex (2,7,9),true,(47051/500000)⟩, ⟨areaIndex (7,8,9),true,(26299/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[21, 392, 397, 404, 42, 409, 13],⟨areaIndex (2,7,8),true,(132087/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 432, 421],⟨areaIndex (0,1,3),true,(94371/250000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 429, 418],⟨areaIndex (0,1,4),true,(381851/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 434, 415],⟨areaIndex (0,2,3),true,(94371/250000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 431, 413],⟨areaIndex (0,2,4),true,(381851/1000000)⟩⟩, .regular ⟨.polynomial 25,[432, 11, 398],⟨areaIndex (0,4,7),true,(64109/200000)⟩⟩,
   .regular ⟨.polynomial 26,[433, 11, 397],⟨areaIndex (0,4,9),true,(189603/500000)⟩⟩, .regular ⟨.polynomial 39,[427, 8, 408],⟨areaIndex (1,3,5),true,(443663/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[428, 8, 406],⟨areaIndex (1,3,8),true,(83759/250000)⟩⟩, .regular ⟨.polynomial 28,[421, 8, 407],⟨areaIndex (2,3,8),true,(318087/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[408, 407, 21],⟨areaIndex (3,8,9),true,(72799/250000)⟩⟩, .regular ⟨.polynomial 40,[406, 404, 27],⟨areaIndex (4,5,7),true,(57933/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(57933/200000)⟩, ⟨areaIndex (3,8,9),true,(72799/250000)⟩, ⟨areaIndex (2,3,8),true,(318087/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(83759/250000)⟩, ⟨areaIndex (1,3,5),true,(443663/1000000)⟩, ⟨areaIndex (0,4,9),true,(189603/500000)⟩,
   ⟨areaIndex (0,4,7),true,(64109/200000)⟩, ⟨areaIndex (0,2,4),true,(381851/1000000)⟩, ⟨areaIndex (0,2,3),true,(94371/250000)⟩,
   ⟨areaIndex (0,1,4),true,(381851/1000000)⟩, ⟨areaIndex (0,1,3),true,(94371/250000)⟩, ⟨areaIndex (2,7,8),true,(132087/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 45,[437, 39, 436, 412, 24],⟨areaIndex (0,3,5),true,(108187/1000000)⟩⟩, .regular ⟨.polynomial 42,[421, 405, 23, 39, 28],⟨areaIndex (2,4,9),true,(20129/200000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 441, 414, 11, 5, 443, 38],⟨areaIndex (1,5,8),true,(43313/250000)⟩⟩, .regular ⟨.polynomial 46,[428, 442, 415, 10, 5, 444, 39],⟨areaIndex (2,5,8),true,(83293/500000)⟩⟩,
   .regular ⟨.polynomial 31,[416, 9, 5, 445, 43, 443, 40],⟨areaIndex (5,8,9),true,(154217/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 34, 409, 15, 10, 437, 39],⟨areaIndex (0,7,9),true,(89893/500000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 35, 410, 10, 44, 438, 40],⟨areaIndex (5,7,9),true,(22179/125000)⟩⟩, .regular ⟨.polynomial 47,[411, 432, 29, 424, 5, 420, 383],⟨areaIndex (2,4,7),true,(123597/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 412, 39, 424, 37, 8, 384],⟨areaIndex (1,4,7),true,(79157/500000)⟩⟩, .regular ⟨.polynomial 33,[8, 412, 421, 14, 446, 423, 386],⟨areaIndex (0,3,8),true,(59283/500000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 449, 425],⟨areaIndex (0,3,4),true,(152283/500000)⟩⟩, .regular ⟨.polynomial 35,[454, 5, 420],⟨areaIndex (0,3,9),true,(182893/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(182893/500000)⟩, ⟨areaIndex (0,3,4),true,(152283/500000)⟩, ⟨areaIndex (0,3,8),true,(59283/500000)⟩,
   ⟨areaIndex (1,4,7),true,(79157/500000)⟩, ⟨areaIndex (2,4,7),true,(123597/1000000)⟩, ⟨areaIndex (5,7,9),true,(22179/125000)⟩,
   ⟨areaIndex (0,7,9),true,(89893/500000)⟩, ⟨areaIndex (5,8,9),true,(154217/1000000)⟩, ⟨areaIndex (2,5,8),true,(83293/500000)⟩,
   ⟨areaIndex (1,5,8),true,(43313/250000)⟩, ⟨areaIndex (2,4,9),true,(20129/200000)⟩, ⟨areaIndex (0,3,5),true,(108187/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 44,[444, 3, 428],⟨areaIndex (1,3,4),true,(172157/500000)⟩⟩, .regular ⟨.polynomial 12,[441, 10, 420],⟨areaIndex (1,4,5),true,(89813/250000)⟩⟩,
   .regular ⟨.polynomial 48,[438, 6, 430],⟨areaIndex (2,3,4),true,(309597/1000000)⟩⟩, .regular ⟨.polynomial 49,[436, 11, 422],⟨areaIndex (2,4,5),true,(176293/500000)⟩⟩,
   .regular ⟨.polynomial 13,[429, 425, 9],⟨areaIndex (3,5,9),true,(45429/125000)⟩⟩, .regular ⟨.polynomial 36,[424, 420, 12],⟨areaIndex (4,5,9),true,(340217/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[7],⟨areaIndex (0,1,3),false,(347717/500000)⟩⟩, .regular ⟨.polynomial 14,[29],⟨areaIndex (0,3,4),false,(155629/250000)⟩⟩,
   .regular ⟨.polynomial 15,[7],⟨areaIndex (0,1,4),false,(327843/500000)⟩⟩, .regular ⟨.polynomial 15,[30],⟨areaIndex (1,3,4),false,(618149/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4],⟨areaIndex (3,4,9),false,(6749/12500)⟩⟩, .regular ⟨.polynomial 17,[6],⟨areaIndex (3,4,5),false,(103341/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(103341/200000)⟩, ⟨areaIndex (3,4,9),false,(6749/12500)⟩, ⟨areaIndex (1,3,4),false,(618149/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(327843/500000)⟩, ⟨areaIndex (0,3,4),false,(155629/250000)⟩, ⟨areaIndex (0,1,3),false,(347717/500000)⟩,
   ⟨areaIndex (4,5,9),true,(340217/1000000)⟩, ⟨areaIndex (3,5,9),true,(45429/125000)⟩, ⟨areaIndex (2,4,5),true,(176293/500000)⟩,
   ⟨areaIndex (2,3,4),true,(309597/1000000)⟩, ⟨areaIndex (1,4,5),true,(89813/250000)⟩, ⟨areaIndex (1,3,4),true,(172157/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.support 19 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [28, 400] ⟨areaIndex (1,5,9),true,(45739/250000)⟩, .support 37 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [28, 41] ⟨areaIndex (1,8,9),true,(35423/200000)⟩,
   .support 38 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [27, 52] ⟨areaIndex (1,3,9),true,(127769/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[8, 459, 470, 42, 464, 24, 439],⟨areaIndex (5,7,8),true,(25933/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[9, 460, 471, 43, 464, 3, 404],⟨areaIndex (5,7,9),false,(80691/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[8, 457, 468, 49, 10, 7],⟨areaIndex (1,3,8),false,(35857/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[9, 458, 469, 50, 479, 428],⟨areaIndex (1,5,8),false,(23689/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[10, 459, 470, 51, 467, 6, 408],⟨areaIndex (5,8,9),false,(391471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[11, 460, 471, 52, 26, 458, 436],⟨areaIndex (7,8,9),true,(105309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[3, 443, 45, 465, 482, 32, 470],⟨areaIndex (0,5,7),true,(19389/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[10, 441, 446, 449, 44, 43, 483],⟨areaIndex (0,1,8),true,(6131/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[11, 442, 447, 450, 478, 41, 1],⟨areaIndex (0,7,8),true,(26933/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(26933/200000)⟩, ⟨areaIndex (0,1,8),true,(6131/31250)⟩, ⟨areaIndex (0,5,7),true,(19389/200000)⟩,
   ⟨areaIndex (7,8,9),true,(105309/1000000)⟩, ⟨areaIndex (5,8,9),false,(391471/1000000)⟩, ⟨areaIndex (1,5,8),false,(23689/50000)⟩,
   ⟨areaIndex (1,3,8),false,(35857/62500)⟩, ⟨areaIndex (5,7,9),false,(80691/200000)⟩, ⟨areaIndex (5,7,8),true,(25933/250000)⟩,
   ⟨areaIndex (1,3,9),true,(127769/1000000)⟩, ⟨areaIndex (1,8,9),true,(35423/200000)⟩, ⟨areaIndex (1,5,9),true,(45739/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[12, 443, 448, 451, 24, 41, 472],⟨areaIndex (0,8,9),true,(193611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[14, 441, 446, 453, 47, 46, 485],⟨areaIndex (0,1,7),true,(38351/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[15, 442, 447, 454, 46, 45, 482],⟨areaIndex (0,2,7),true,(38351/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[16, 443, 448, 455, 43, 25, 14],⟨areaIndex (1,5,7),true,(64557/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[17, 444, 449, 456, 43, 468, 14],⟨areaIndex (1,7,8),true,(74589/500000)⟩⟩, .regular ⟨.polynomial 21,[3, 484, 473],⟨areaIndex (0,1,3),true,(75551/200000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 481, 470],⟨areaIndex (0,1,4),true,(23887/62500)⟩⟩, .regular ⟨.polynomial 23,[4, 486, 467],⟨areaIndex (0,2,3),true,(75551/200000)⟩⟩,
   .regular ⟨.polynomial 25,[483, 8, 449],⟨areaIndex (0,4,7),true,(64133/200000)⟩⟩, .regular ⟨.polynomial 26,[484, 8, 448],⟨areaIndex (0,4,9),true,(379611/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[478, 6, 459],⟨areaIndex (1,3,5),true,(111057/250000)⟩⟩, .regular ⟨.polynomial 27,[479, 6, 457],⟨areaIndex (1,3,8),true,(167589/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(167589/500000)⟩, ⟨areaIndex (1,3,5),true,(111057/250000)⟩, ⟨areaIndex (0,4,9),true,(379611/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(64133/200000)⟩, ⟨areaIndex (0,2,3),true,(75551/200000)⟩, ⟨areaIndex (0,1,4),true,(23887/62500)⟩,
   ⟨areaIndex (0,1,3),true,(75551/200000)⟩, ⟨areaIndex (1,7,8),true,(74589/500000)⟩, ⟨areaIndex (1,5,7),true,(64557/250000)⟩,
   ⟨areaIndex (0,2,7),true,(38351/200000)⟩, ⟨areaIndex (0,1,7),true,(38351/200000)⟩, ⟨areaIndex (0,8,9),true,(193611/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 29,[458, 457, 15],⟨areaIndex (3,8,9),true,(291309/1000000)⟩⟩, .regular ⟨.polynomial 40,[456, 454, 21],⟨areaIndex (4,5,7),true,(72433/250000)⟩⟩,
   .regular ⟨.polynomial 45,[487, 33, 486, 462, 18],⟨areaIndex (0,3,5),true,(6777/62500)⟩⟩, .regular ⟨.polynomial 30,[4, 490, 463, 8, 3, 492, 31],⟨areaIndex (1,5,8),true,(34707/200000)⟩⟩,
   .regular ⟨.polynomial 31,[464, 6, 3, 493, 35, 491, 32],⟨areaIndex (5,8,9),true,(6181/40000)⟩⟩, .regular ⟨.polynomial 32,[8, 26, 457, 11, 7, 485, 31],⟨areaIndex (0,7,9),true,(7209/40000)⟩⟩,
   .regular ⟨.polynomial 41,[25, 32, 458, 7, 36, 486, 4],⟨areaIndex (1,3,9),false,(76123/125000)⟩⟩, .regular ⟨.polynomial 41,[5, 28, 459, 8, 37, 487, 33],⟨areaIndex (5,7,9),true,(35581/200000)⟩⟩,
   .regular ⟨.polynomial 50,[41, 31, 473, 491, 40, 29, 429],⟨areaIndex (1,4,9),true,(17703/100000)⟩⟩, .regular ⟨.polynomial 43,[10, 461, 32, 473, 30, 7, 433],⟨areaIndex (1,4,7),true,(15861/100000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 461, 470, 12, 495, 472, 435],⟨areaIndex (0,3,8),true,(59333/500000)⟩⟩, .regular ⟨.polynomial 10,[0, 498, 474],⟨areaIndex (0,3,4),true,(152333/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(152333/500000)⟩, ⟨areaIndex (0,3,8),true,(59333/500000)⟩, ⟨areaIndex (1,4,7),true,(15861/100000)⟩,
   ⟨areaIndex (1,4,9),true,(17703/100000)⟩, ⟨areaIndex (5,7,9),true,(35581/200000)⟩, ⟨areaIndex (1,3,9),false,(76123/125000)⟩,
   ⟨areaIndex (0,7,9),true,(7209/40000)⟩, ⟨areaIndex (5,8,9),true,(6181/40000)⟩, ⟨areaIndex (1,5,8),true,(34707/200000)⟩,
   ⟨areaIndex (0,3,5),true,(6777/62500)⟩, ⟨areaIndex (4,5,7),true,(72433/250000)⟩, ⟨areaIndex (3,8,9),true,(291309/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 35,[503, 6, 469],⟨areaIndex (0,3,9),true,(14649/40000)⟩⟩, .regular ⟨.polynomial 44,[493, 3, 477],⟨areaIndex (1,3,4),true,(34461/100000)⟩⟩,
   .regular ⟨.polynomial 51,[32, 31, 474],⟨areaIndex (1,3,5),false,(238623/250000)⟩⟩, .regular ⟨.polynomial 12,[491, 11, 470],⟨areaIndex (1,4,5),true,(71907/200000)⟩⟩,
   .regular ⟨.polynomial 13,[477, 473, 8],⟨areaIndex (3,5,9),true,(72781/200000)⟩⟩, .regular ⟨.polynomial 36,[472, 468, 12],⟨areaIndex (4,5,9),true,(13621/40000)⟩⟩,
   .regular ⟨.polynomial 14,[6],⟨areaIndex (0,1,3),false,(347667/500000)⟩⟩, .regular ⟨.polynomial 14,[25],⟨areaIndex (0,3,4),false,(124449/200000)⟩⟩,
   .regular ⟨.polynomial 15,[6],⟨areaIndex (0,1,4),false,(65539/100000)⟩⟩, .regular ⟨.polynomial 15,[26],⟨areaIndex (1,3,4),false,(38613/62500)⟩⟩,
   .regular ⟨.polynomial 16,[4],⟨areaIndex (3,4,9),false,(134903/250000)⟩⟩, .regular ⟨.polynomial 17,[6],⟨areaIndex (3,4,5),false,(64529/125000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(64529/125000)⟩, ⟨areaIndex (3,4,9),false,(134903/250000)⟩, ⟨areaIndex (1,3,4),false,(38613/62500)⟩,
   ⟨areaIndex (0,1,4),false,(65539/100000)⟩, ⟨areaIndex (0,3,4),false,(124449/200000)⟩, ⟨areaIndex (0,1,3),false,(347667/500000)⟩,
   ⟨areaIndex (4,5,9),true,(13621/40000)⟩, ⟨areaIndex (3,5,9),true,(72781/200000)⟩, ⟨areaIndex (1,4,5),true,(71907/200000)⟩,
   ⟨areaIndex (1,3,5),false,(238623/250000)⟩, ⟨areaIndex (1,3,4),true,(34461/100000)⟩, ⟨areaIndex (0,3,9),true,(14649/40000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.support 19 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [25, 448] ⟨areaIndex (1,5,9),true,(183189/1000000)⟩, .support 38 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [24, 43] ⟨areaIndex (1,3,9),true,(127939/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[7, 506, 517, 36, 7],⟨areaIndex (0,1,7),false,(254667/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[8, 507, 518, 37, 523, 475],⟨areaIndex (0,7,9),false,(282071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[9, 508, 519, 38, 33, 6],⟨areaIndex (1,4,7),false,(401429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[10, 509, 520, 39, 526, 14],⟨areaIndex (1,5,7),false,(68673/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[11, 510, 521, 40, 514, 5, 454],⟨areaIndex (5,7,9),false,(80679/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[10, 507, 518, 44, 10],⟨areaIndex (0,1,8),false,(46939/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[11, 508, 519, 45, 38, 12],⟨areaIndex (0,3,8),false,(392049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[12, 509, 520, 46, 14, 11],⟨areaIndex (1,3,8),false,(573459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[13, 510, 521, 47, 531, 480],⟨areaIndex (1,5,8),false,(473687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[14, 511, 522, 48, 29, 509, 487],⟨areaIndex (7,8,9),true,(105377/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(105377/1000000)⟩, ⟨areaIndex (1,5,8),false,(473687/1000000)⟩, ⟨areaIndex (1,3,8),false,(573459/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(392049/1000000)⟩, ⟨areaIndex (0,1,8),false,(46939/100000)⟩, ⟨areaIndex (5,7,9),false,(80679/200000)⟩,
   ⟨areaIndex (1,5,7),false,(68673/100000)⟩, ⟨areaIndex (1,4,7),false,(401429/1000000)⟩, ⟨areaIndex (0,7,9),false,(282071/500000)⟩,
   ⟨areaIndex (0,1,7),false,(254667/500000)⟩, ⟨areaIndex (1,3,9),true,(127939/1000000)⟩, ⟨areaIndex (1,5,9),true,(183189/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[12, 491, 496, 499, 13, 460],⟨areaIndex (3,8,9),false,(240879/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[14, 489, 494, 501, 43, 42, 533],⟨areaIndex (0,1,7),true,(191917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[15, 490, 495, 502, 39, 22, 13],⟨areaIndex (1,5,7),true,(25857/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[16, 491, 496, 503, 15, 464],⟨areaIndex (4,5,7),false,(482901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,9, false⟩,[3, 4, 497, 498, 3],⟨areaIndex (3,7,9),false,(283381/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(283381/1000000)⟩, ⟨areaIndex (4,5,7),false,(482901/1000000)⟩, ⟨areaIndex (1,5,7),true,(25857/100000)⟩,
   ⟨areaIndex (0,1,7),true,(191917/1000000)⟩, ⟨areaIndex (3,8,9),false,(240879/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(75551/200000)⟩, ⟨areaIndex (0,1,3),false,(347667/500000)⟩,
   ⟨areaIndex (0,1,4),true,(23887/62500)⟩, ⟨areaIndex (0,1,4),false,(65539/100000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(191917/1000000)⟩, ⟨areaIndex (0,1,7),false,(254667/500000)⟩, ⟨areaIndex (0,1,8),false,(46939/100000)⟩,
   ⟨areaIndex (0,2,3),true,(75551/200000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,4),true,(152333/500000)⟩, ⟨areaIndex (0,3,4),false,(124449/200000)⟩, ⟨areaIndex (0,3,5),true,(6777/62500)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),false,(392049/1000000)⟩, ⟨areaIndex (0,3,9),true,(14649/40000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(119666066931/200000000000)⟩, ⟨areaIndex (0,4,7),true,(64133/200000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(379611/1000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(7209/40000)⟩, ⟨areaIndex (0,7,9),false,(282071/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),false,(38613/62500)⟩, ⟨areaIndex (1,3,5),true,(111057/250000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(167589/500000)⟩, ⟨areaIndex (1,3,8),false,(573459/1000000)⟩, ⟨areaIndex (1,3,9),true,(127939/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(76123/125000)⟩, ⟨areaIndex (1,4,7),true,(15861/100000)⟩, ⟨areaIndex (1,4,7),false,(401429/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(17703/100000)⟩, ⟨areaIndex (1,5,7),true,(25857/100000)⟩,
   ⟨areaIndex (1,5,7),false,(68673/100000)⟩, ⟨areaIndex (1,5,8),false,(473687/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),false,(134903/250000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(72781/200000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(283381/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(72433/250000)⟩, ⟨areaIndex (4,5,7),false,(482901/1000000)⟩, ⟨areaIndex (4,5,9),true,(13621/40000)⟩,
   ⟨areaIndex (4,5,9),false,(601137/1000000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(35581/200000)⟩,
   ⟨areaIndex (5,7,9),false,(80679/200000)⟩]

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
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hsub : exported.all (state40.contains) = true := by decide +kernel
  intro e he
  exact hb41 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmpmpmStage2
