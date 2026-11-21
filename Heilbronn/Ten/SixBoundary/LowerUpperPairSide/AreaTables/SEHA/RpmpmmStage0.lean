module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((119863/1000000),(865791/1000000)), ((21133/200000),(645551/1000000)), ((212863/1000000),(177089/200000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) false, Bracket.fact (4,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(102997400301/500000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (102997400301/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 3 4 5 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 7 0 1 3 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 5 0 4 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 7 2 3 5 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 8 0 2 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 9 0 2 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 9 0 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,3,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,5,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,3,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,5,7) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 3 5 2 4 7 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 4 7 0 2 3 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 7 9 2 3 4 5

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,4,5,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,3,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,3,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,3,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (3,8,9) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 40, 16],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 35, 16],⟨areaIndex (0,3,8),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[32, 27, 30, 28, 6],⟨areaIndex (2,5,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 3,[46, 19, 43, 29, 9],⟨areaIndex (2,3,7),true,(24409/250000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 18, 45, 29, 6],⟨areaIndex (0,3,9),true,(8333/62500)⟩⟩, .regular ⟨.polynomial 5,[46, 18, 45, 20, 3],⟨areaIndex (3,5,7),true,(105441/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[44, 23, 42, 26, 13],⟨areaIndex (4,5,9),true,(114271/1000000)⟩⟩, .regular ⟨.polynomial 7,[51, 33, 48, 37, 10],⟨areaIndex (0,2,5),true,(26073/200000)⟩⟩,
   .regular ⟨.polynomial 8,[49, 16, 42, 2, 7],⟨areaIndex (3,5,8),true,(26777/250000)⟩⟩, .regular ⟨.polynomial 9,[20, 4, 18, 50, 2, 49, 16],⟨areaIndex (5,7,9),true,(51581/500000)⟩⟩,
   .regular ⟨.polynomial 10,[55, 33, 51, 39, 54, 6, 13],⟨areaIndex (0,2,7),true,(23389/200000)⟩⟩, .regular ⟨.polynomial 11,[20, 52, 43, 31, 47, 5, 11],⟨areaIndex (0,4,7),true,(116583/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(116583/1000000)⟩, ⟨areaIndex (0,2,7),true,(23389/200000)⟩, ⟨areaIndex (5,7,9),true,(51581/500000)⟩,
   ⟨areaIndex (3,5,8),true,(26777/250000)⟩, ⟨areaIndex (0,2,5),true,(26073/200000)⟩, ⟨areaIndex (4,5,9),true,(114271/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(105441/1000000)⟩, ⟨areaIndex (0,3,9),true,(8333/62500)⟩, ⟨areaIndex (2,3,7),true,(24409/250000)⟩,
   ⟨areaIndex (2,5,9),true,(52731/500000)⟩, ⟨areaIndex (0,3,8),false,(694137/1000000)⟩, ⟨areaIndex (0,5,7),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[38, 21, 9, 31, 37, 23, 12],⟨areaIndex (2,4,7),true,(2039/20000)⟩⟩, .regular ⟨.polynomial 13,[56, 23, 39, 50, 5, 31, 19],⟨areaIndex (2,4,8),true,(111411/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[57, 4, 55, 35, 6, 26, 16],⟨areaIndex (0,7,9),true,(12999/125000)⟩⟩, .regular ⟨.polynomial 15,[35, 0, 53, 27, 56, 24, 22],⟨areaIndex (5,7,9),true,(29499/250000)⟩⟩,
   .regular ⟨.polynomial 16,[56, 4, 35],⟨areaIndex (0,3,4),true,(302583/1000000)⟩⟩, .regular ⟨.polynomial 17,[23, 57, 11],⟨areaIndex (0,5,7),false,(21303/31250)⟩⟩,
   .regular ⟨.polynomial 18,[24, 52, 9],⟨areaIndex (0,3,8),false,(680029/1000000)⟩⟩, .regular ⟨.polynomial 19,[15, 6, 38],⟨areaIndex (2,3,4),true,(146293/500000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 42, 30],⟨areaIndex (2,4,5),true,(297411/1000000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (0,1,3),false,(697417/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[42],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 23,[61],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (0,1,3),false,(697417/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(297411/1000000)⟩, ⟨areaIndex (2,3,4),true,(146293/500000)⟩, ⟨areaIndex (0,3,8),false,(680029/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(21303/31250)⟩, ⟨areaIndex (0,3,4),true,(302583/1000000)⟩, ⟨areaIndex (5,7,9),true,(29499/250000)⟩,
   ⟨areaIndex (0,7,9),true,(12999/125000)⟩, ⟨areaIndex (2,4,8),true,(111411/1000000)⟩, ⟨areaIndex (2,4,7),true,(2039/20000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[44],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(702589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[32, 20, 61, 66, 69, 52],⟨areaIndex (2,3,7),true,(100887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[33, 21, 62, 67, 3, 2],⟨areaIndex (2,5,7),false,(334539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[34, 22, 63, 68, 70, 53, 25],⟨areaIndex (2,7,9),true,(23579/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[35, 20, 63, 68, 72, 5],⟨areaIndex (0,2,8),true,(56373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[36, 21, 64, 69, 72, 55, 27],⟨areaIndex (2,8,9),true,(1939/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[12, 44, 64, 71, 72, 22],⟨areaIndex (3,5,7),true,(54779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[37, 42, 66, 69, 75, 12, 58],⟨areaIndex (2,3,8),true,(146563/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[38, 43, 67, 70, 22, 20, 56],⟨areaIndex (2,7,8),true,(15621/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[16, 42, 67, 68, 17, 54, 53],⟨areaIndex (3,4,8),true,(15199/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[17, 43, 68, 69, 76, 3],⟨areaIndex (3,5,8),true,(13703/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(13703/125000)⟩, ⟨areaIndex (3,4,8),true,(15199/125000)⟩, ⟨areaIndex (2,7,8),true,(15621/125000)⟩,
   ⟨areaIndex (2,3,8),true,(146563/500000)⟩, ⟨areaIndex (3,5,7),true,(54779/500000)⟩, ⟨areaIndex (2,8,9),true,(1939/20000)⟩,
   ⟨areaIndex (0,2,8),true,(56373/500000)⟩, ⟨areaIndex (2,7,9),true,(23579/250000)⟩, ⟨areaIndex (2,5,7),false,(334539/500000)⟩,
   ⟨areaIndex (2,3,7),true,(100887/1000000)⟩, ⟨areaIndex (2,3,4),false,(702589/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[10, 55, 23, 9, 12, 77, 74],⟨areaIndex (0,5,7),true,(339219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[11, 56, 24, 10, 7, 76, 74],⟨areaIndex (0,7,8),true,(122603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[13, 2, 60, 5, 81, 44],⟨areaIndex (0,3,8),false,(327857/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[14, 3, 61, 6, 14],⟨areaIndex (2,3,8),false,(88047/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 53, 6, 13, 19, 60, 50],⟨areaIndex (4,5,7),true,(29997/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[13, 49, 7, 63, 67, 9],⟨areaIndex (3,5,8),true,(27923/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[43, 51, 54, 61, 9, 28, 11],⟨areaIndex (2,7,8),true,(15647/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[20, 27, 55, 11, 86, 19, 85],⟨areaIndex (0,2,7),true,(67757/500000)⟩⟩,
   .regular ⟨.polynomial 0,[50, 84, 12],⟨areaIndex (0,5,7),false,(677579/1000000)⟩⟩, .regular ⟨.polynomial 26,[85, 7, 58],⟨areaIndex (0,3,8),true,(308603/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[68, 3, 54],⟨areaIndex (2,5,7),true,(38897/125000)⟩⟩, .regular ⟨.polynomial 28,[93, 74, 91, 78, 25],⟨areaIndex (1,2,5),true,(20989/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(20989/200000)⟩, ⟨areaIndex (2,5,7),true,(38897/125000)⟩, ⟨areaIndex (0,3,8),true,(308603/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(677579/1000000)⟩, ⟨areaIndex (0,2,7),true,(67757/500000)⟩, ⟨areaIndex (2,7,8),true,(15647/125000)⟩,
   ⟨areaIndex (3,5,8),true,(27923/250000)⟩, ⟨areaIndex (4,5,7),true,(29997/250000)⟩, ⟨areaIndex (2,3,8),false,(88047/125000)⟩,
   ⟨areaIndex (0,3,8),false,(327857/500000)⟩, ⟨areaIndex (0,7,8),true,(122603/1000000)⟩, ⟨areaIndex (0,5,7),true,(339219/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 2,[0, 73, 76, 74, 52],⟨areaIndex (2,5,9),true,(107063/1000000)⟩⟩, .regular ⟨.polynomial 3,[92, 17, 89, 75, 55],⟨areaIndex (2,3,7),true,(101963/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[91, 63, 90, 8, 11],⟨areaIndex (3,5,7),true,(114271/1000000)⟩⟩, .regular ⟨.polynomial 29,[27, 9, 92, 73, 26],⟨areaIndex (0,5,8),true,(105517/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[93, 60, 0, 1, 7],⟨areaIndex (3,5,8),true,(14131/125000)⟩⟩, .regular ⟨.polynomial 30,[62, 79, 24, 73, 77, 2, 30],⟨areaIndex (2,4,7),true,(1333/12500)⟩⟩,
   .regular ⟨.polynomial 31,[97, 13, 95, 0, 30, 73, 29],⟨areaIndex (0,4,7),true,(17579/125000)⟩⟩, .regular ⟨.polynomial 12,[81, 64, 6, 74, 80, 14, 32],⟨areaIndex (2,4,7),true,(108821/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[99, 66, 82, 93, 32, 21, 62],⟨areaIndex (2,4,8),true,(6809/50000)⟩⟩, .regular ⟨.polynomial 32,[77, 28, 36, 69, 83, 66, 31],⟨areaIndex (5,7,9),true,(28743/200000)⟩⟩,
   .regular ⟨.polynomial 16,[98, 3, 77],⟨areaIndex (0,3,4),true,(40829/125000)⟩⟩, .regular ⟨.polynomial 17,[65, 99, 8],⟨areaIndex (0,5,7),false,(336433/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(336433/500000)⟩, ⟨areaIndex (0,3,4),true,(40829/125000)⟩, ⟨areaIndex (5,7,9),true,(28743/200000)⟩,
   ⟨areaIndex (2,4,8),true,(6809/50000)⟩, ⟨areaIndex (2,4,7),true,(108821/1000000)⟩, ⟨areaIndex (0,4,7),true,(17579/125000)⟩,
   ⟨areaIndex (2,4,7),true,(1333/12500)⟩, ⟨areaIndex (3,5,8),true,(14131/125000)⟩, ⟨areaIndex (0,5,8),true,(105517/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(114271/1000000)⟩, ⟨areaIndex (2,3,7),true,(101963/1000000)⟩, ⟨areaIndex (2,5,9),true,(107063/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[97, 8, 70],⟨areaIndex (0,4,5),true,(291517/1000000)⟩⟩, .regular ⟨.polynomial 34,[11, 18, 74],⟨areaIndex (2,3,8),true,(320139/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 84, 72],⟨areaIndex (2,4,5),true,(16109/50000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (0,1,3),false,(84171/125000)⟩⟩,
   .regular ⟨.polynomial 23,[3],⟨areaIndex (0,2,5),true,(291517/1000000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,4),false,(33891/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[72, 15, 29, 106, 109, 92],⟨areaIndex (2,3,7),true,(20639/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[73, 16, 30, 107, 2, 42],⟨areaIndex (2,5,7),false,(131111/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[74, 17, 31, 108, 110, 93, 19],⟨areaIndex (2,7,9),true,(18897/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[75, 16, 17, 23, 112, 4],⟨areaIndex (0,2,8),true,(12979/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[31, 83, 32, 110, 111, 17],⟨areaIndex (3,5,7),true,(114463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[76, 81, 19, 108, 27, 15, 24],⟨areaIndex (2,7,8),true,(68137/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(68137/500000)⟩, ⟨areaIndex (3,5,7),true,(114463/1000000)⟩, ⟨areaIndex (0,2,8),true,(12979/100000)⟩,
   ⟨areaIndex (2,7,9),true,(18897/200000)⟩, ⟨areaIndex (2,5,7),false,(131111/200000)⟩, ⟨areaIndex (2,3,7),true,(20639/200000)⟩,
   ⟨areaIndex (2,3,4),false,(33891/50000)⟩, ⟨areaIndex (0,2,5),true,(291517/1000000)⟩, ⟨areaIndex (0,1,3),false,(84171/125000)⟩,
   ⟨areaIndex (2,4,5),true,(16109/50000)⟩, ⟨areaIndex (2,3,8),true,(320139/1000000)⟩, ⟨areaIndex (0,4,5),true,(291517/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[12, 80, 34, 20, 13, 92, 91],⟨areaIndex (3,4,8),true,(125291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[13, 81, 35, 21, 114, 2],⟨areaIndex (3,5,8),true,(11387/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[8, 93, 18, 7, 9, 115, 13],⟨areaIndex (0,5,7),true,(356133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[9, 94, 19, 8, 5, 29, 112],⟨areaIndex (0,7,8),true,(132661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[51, 2, 98, 14, 119, 82],⟨areaIndex (0,3,8),false,(650517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[52, 3, 99, 15, 52],⟨areaIndex (2,3,8),false,(70013/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 91, 6, 11, 15, 98, 88],⟨areaIndex (4,5,7),true,(61721/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 87, 7, 101, 105, 8],⟨areaIndex (3,5,8),true,(28673/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[57, 22, 92, 9, 123, 15, 122],⟨areaIndex (0,2,7),true,(14147/100000)⟩⟩, .regular ⟨.polynomial 26,[121, 5, 94],⟨areaIndex (0,3,8),true,(318661/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[104, 10, 90],⟨areaIndex (2,5,7),true,(161137/500000)⟩⟩, .regular ⟨.polynomial 28,[129, 110, 127, 114, 19],⟨areaIndex (1,2,5),true,(108693/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(108693/1000000)⟩, ⟨areaIndex (2,5,7),true,(161137/500000)⟩, ⟨areaIndex (0,3,8),true,(318661/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(14147/100000)⟩, ⟨areaIndex (3,5,8),true,(28673/250000)⟩, ⟨areaIndex (4,5,7),true,(61721/500000)⟩,
   ⟨areaIndex (2,3,8),false,(70013/100000)⟩, ⟨areaIndex (0,3,8),false,(650517/1000000)⟩, ⟨areaIndex (0,7,8),true,(132661/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(356133/1000000)⟩, ⟨areaIndex (3,5,8),true,(11387/100000)⟩, ⟨areaIndex (3,4,8),true,(125291/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 2,[0, 109, 112, 110, 88],⟨areaIndex (2,5,9),true,(21513/200000)⟩⟩, .regular ⟨.polynomial 3,[128, 14, 125, 111, 91],⟨areaIndex (2,3,7),true,(20649/200000)⟩⟩,
   .regular ⟨.polynomial 5,[127, 99, 126, 6, 9],⟨areaIndex (3,5,7),true,(115613/1000000)⟩⟩, .regular ⟨.polynomial 29,[22, 7, 128, 109, 62],⟨areaIndex (0,5,8),true,(54011/500000)⟩⟩,
   .regular ⟨.polynomial 35,[114, 96, 110, 1, 20],⟨areaIndex (3,5,8),true,(22971/200000)⟩⟩, .regular ⟨.polynomial 31,[132, 10, 130, 33, 24, 108, 64],⟨areaIndex (0,4,7),true,(7223/50000)⟩⟩,
   .regular ⟨.polynomial 12,[116, 99, 5, 109, 115, 11, 67],⟨areaIndex (2,4,7),true,(109289/1000000)⟩⟩, .regular ⟨.polynomial 13,[134, 101, 117, 128, 26, 18, 97],⟨areaIndex (2,4,8),true,(69567/500000)⟩⟩,
   .regular ⟨.polynomial 32,[112, 23, 29, 104, 118, 101, 26],⟨areaIndex (5,7,9),true,(38097/250000)⟩⟩, .regular ⟨.polynomial 16,[133, 3, 112],⟨areaIndex (0,3,4),true,(16523/50000)⟩⟩,
   .regular ⟨.polynomial 17,[100, 134, 7],⟨areaIndex (0,5,7),false,(167881/250000)⟩⟩, .regular ⟨.polynomial 33,[132, 7, 105],⟨areaIndex (0,4,5),true,(147011/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(147011/500000)⟩, ⟨areaIndex (0,5,7),false,(167881/250000)⟩, ⟨areaIndex (0,3,4),true,(16523/50000)⟩,
   ⟨areaIndex (5,7,9),true,(38097/250000)⟩, ⟨areaIndex (2,4,8),true,(69567/500000)⟩, ⟨areaIndex (2,4,7),true,(109289/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(7223/50000)⟩, ⟨areaIndex (3,5,8),true,(22971/200000)⟩, ⟨areaIndex (0,5,8),true,(54011/500000)⟩,
   ⟨areaIndex (3,5,7),true,(115613/1000000)⟩, ⟨areaIndex (2,3,7),true,(20649/200000)⟩, ⟨areaIndex (2,5,9),true,(21513/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 36,[71, 118, 7],⟨areaIndex (2,3,8),false,(139829/200000)⟩⟩, .regular ⟨.polynomial 34,[11, 25, 110],⟨areaIndex (2,3,8),true,(332519/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 120, 108],⟨areaIndex (2,4,5),true,(162567/500000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (0,1,3),false,(33477/50000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (0,2,5),true,(147011/500000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,4),false,(337433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[108, 15, 27, 142, 145, 128],⟨areaIndex (2,3,7),true,(20709/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[109, 16, 28, 143, 2, 78],⟨areaIndex (2,5,7),false,(326699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[110, 17, 29, 144, 146, 129, 19],⟨areaIndex (2,7,9),true,(94539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[111, 16, 17, 23, 148, 4],⟨areaIndex (0,2,8),true,(134683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[29, 119, 30, 146, 147, 17],⟨areaIndex (3,5,7),true,(28909/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[112, 117, 19, 144, 26, 16, 24],⟨areaIndex (2,7,8),true,(69337/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(69337/500000)⟩, ⟨areaIndex (3,5,7),true,(28909/250000)⟩, ⟨areaIndex (0,2,8),true,(134683/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(94539/1000000)⟩, ⟨areaIndex (2,5,7),false,(326699/500000)⟩, ⟨areaIndex (2,3,7),true,(20709/200000)⟩,
   ⟨areaIndex (2,3,4),false,(337433/500000)⟩, ⟨areaIndex (0,2,5),true,(147011/500000)⟩, ⟨areaIndex (0,1,3),false,(33477/50000)⟩,
   ⟨areaIndex (2,4,5),true,(162567/500000)⟩, ⟨areaIndex (2,3,8),true,(332519/1000000)⟩, ⟨areaIndex (2,3,8),false,(139829/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[13, 116, 32, 20, 14, 128, 127],⟨areaIndex (3,4,8),true,(62943/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 128, 18, 6, 8, 150, 13],⟨areaIndex (0,5,7),true,(71759/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[8, 129, 19, 7, 4, 28, 147],⟨areaIndex (0,7,8),true,(16911/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[86, 22, 133, 13, 154, 117],⟨areaIndex (0,3,8),false,(20291/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[15, 125, 4, 9, 13, 132, 122],⟨areaIndex (4,5,7),true,(61939/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 121, 5, 135, 139, 6],⟨areaIndex (3,5,8),true,(115237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[91, 21, 126, 7, 157, 13, 156],⟨areaIndex (0,2,7),true,(35819/250000)⟩⟩, .regular ⟨.polynomial 26,[155, 4, 128],⟨areaIndex (0,3,8),true,(40161/125000)⟩⟩,
   .regular ⟨.polynomial 27,[138, 8, 124],⟨areaIndex (2,5,7),true,(162337/500000)⟩⟩, .regular ⟨.polynomial 28,[163, 144, 161, 148, 17],⟨areaIndex (1,2,5),true,(21863/200000)⟩⟩,
   .regular ⟨.polynomial 2,[0, 143, 146, 144, 122],⟨areaIndex (2,5,9),true,(1682/15625)⟩⟩, .regular ⟨.polynomial 3,[162, 12, 159, 145, 125],⟨areaIndex (2,3,7),true,(103551/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(103551/1000000)⟩, ⟨areaIndex (2,5,9),true,(1682/15625)⟩, ⟨areaIndex (1,2,5),true,(21863/200000)⟩,
   ⟨areaIndex (2,5,7),true,(162337/500000)⟩, ⟨areaIndex (0,3,8),true,(40161/125000)⟩, ⟨areaIndex (0,2,7),true,(35819/250000)⟩,
   ⟨areaIndex (3,5,8),true,(115237/1000000)⟩, ⟨areaIndex (4,5,7),true,(61939/500000)⟩, ⟨areaIndex (0,3,8),false,(20291/31250)⟩,
   ⟨areaIndex (0,7,8),true,(16911/125000)⟩, ⟨areaIndex (0,5,7),true,(71759/200000)⟩, ⟨areaIndex (3,4,8),true,(62943/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 5,[161, 133, 160, 6, 8],⟨areaIndex (3,5,7),true,(23181/200000)⟩⟩, .regular ⟨.polynomial 29,[20, 7, 162, 143, 96],⟨areaIndex (0,5,8),true,(27129/250000)⟩⟩,
   .regular ⟨.polynomial 35,[148, 130, 144, 1, 18],⟨areaIndex (3,5,8),true,(28819/250000)⟩⟩, .regular ⟨.polynomial 31,[166, 10, 164, 32, 22, 142, 98],⟨areaIndex (0,4,7),true,(72593/500000)⟩⟩,
   .regular ⟨.polynomial 12,[150, 133, 5, 143, 149, 11, 101],⟨areaIndex (2,4,7),true,(2187/20000)⟩⟩, .regular ⟨.polynomial 13,[168, 135, 151, 162, 24, 16, 131],⟨areaIndex (2,4,8),true,(13969/100000)⟩⟩,
   .regular ⟨.polynomial 32,[146, 21, 27, 138, 152, 135, 24],⟨areaIndex (5,7,9),true,(153469/1000000)⟩⟩, .regular ⟨.polynomial 16,[167, 3, 146],⟨areaIndex (0,3,4),true,(165593/500000)⟩⟩,
   .regular ⟨.polynomial 17,[134, 168, 7],⟨areaIndex (0,5,7),false,(10488/15625)⟩⟩, .regular ⟨.polynomial 33,[166, 7, 139],⟨areaIndex (0,4,5),true,(73629/250000)⟩⟩,
   .regular ⟨.polynomial 36,[105, 152, 7],⟨areaIndex (2,3,8),false,(174681/250000)⟩⟩, .regular ⟨.polynomial 34,[11, 23, 144],⟨areaIndex (2,3,8),true,(13409/40000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(13409/40000)⟩, ⟨areaIndex (2,3,8),false,(174681/250000)⟩, ⟨areaIndex (0,4,5),true,(73629/250000)⟩,
   ⟨areaIndex (0,5,7),false,(10488/15625)⟩, ⟨areaIndex (0,3,4),true,(165593/500000)⟩, ⟨areaIndex (5,7,9),true,(153469/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(13969/100000)⟩, ⟨areaIndex (2,4,7),true,(2187/20000)⟩, ⟨areaIndex (0,4,7),true,(72593/500000)⟩,
   ⟨areaIndex (3,5,8),true,(28819/250000)⟩, ⟨areaIndex (0,5,8),true,(27129/250000)⟩, ⟨areaIndex (3,5,7),true,(23181/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 20,[6, 154, 142],⟨areaIndex (2,4,5),true,(32569/100000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (0,1,3),false,(334407/500000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (0,2,5),true,(73629/250000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,4),false,(67431/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[142, 15, 26, 176, 179, 162],⟨areaIndex (2,3,7),true,(51811/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[143, 16, 27, 177, 2, 112],⟨areaIndex (2,5,7),false,(130587/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[144, 17, 28, 178, 180, 163, 19],⟨areaIndex (2,7,9),true,(94547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[145, 16, 17, 23, 182, 4],⟨areaIndex (0,2,8),true,(13587/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[28, 153, 29, 180, 181, 17],⟨areaIndex (3,5,7),true,(115911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[146, 151, 19, 178, 26, 16, 24],⟨areaIndex (2,7,8),true,(17403/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[13, 150, 31, 20, 14, 162, 161],⟨areaIndex (3,4,8),true,(63/500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 162, 18, 6, 8, 184, 13],⟨areaIndex (0,5,7),true,(179649/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(179649/500000)⟩, ⟨areaIndex (3,4,8),true,(63/500)⟩, ⟨areaIndex (2,7,8),true,(17403/125000)⟩,
   ⟨areaIndex (3,5,7),true,(115911/1000000)⟩, ⟨areaIndex (0,2,8),true,(13587/100000)⟩, ⟨areaIndex (2,7,9),true,(94547/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(130587/200000)⟩, ⟨areaIndex (2,3,7),true,(51811/500000)⟩, ⟨areaIndex (2,3,4),false,(67431/100000)⟩,
   ⟨areaIndex (0,2,5),true,(73629/250000)⟩, ⟨areaIndex (0,1,3),false,(334407/500000)⟩, ⟨areaIndex (2,4,5),true,(32569/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[8, 163, 19, 7, 4, 28, 181],⟨areaIndex (0,7,8),true,(135933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[120, 22, 167, 13, 188, 151],⟨areaIndex (0,3,8),false,(162199/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[15, 159, 4, 9, 13, 166, 156],⟨areaIndex (4,5,7),true,(12397/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 155, 5, 169, 173, 6],⟨areaIndex (3,5,8),true,(57679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[125, 21, 160, 7, 191, 13, 190],⟨areaIndex (0,2,7),true,(71761/500000)⟩⟩, .regular ⟨.polynomial 26,[189, 4, 162],⟨areaIndex (0,3,8),true,(321933/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[172, 8, 158],⟨areaIndex (2,5,7),true,(40653/125000)⟩⟩, .regular ⟨.polynomial 28,[197, 178, 195, 182, 17],⟨areaIndex (1,2,5),true,(54717/500000)⟩⟩,
   .regular ⟨.polynomial 2,[0, 177, 180, 178, 156],⟨areaIndex (2,5,9),true,(6729/62500)⟩⟩, .regular ⟨.polynomial 3,[196, 12, 193, 179, 159],⟨areaIndex (2,3,7),true,(103623/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[195, 167, 194, 6, 8],⟨areaIndex (3,5,7),true,(23203/200000)⟩⟩, .regular ⟨.polynomial 29,[20, 7, 196, 177, 130],⟨areaIndex (0,5,8),true,(54309/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(54309/500000)⟩, ⟨areaIndex (3,5,7),true,(23203/200000)⟩, ⟨areaIndex (2,3,7),true,(103623/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(6729/62500)⟩, ⟨areaIndex (1,2,5),true,(54717/500000)⟩, ⟨areaIndex (2,5,7),true,(40653/125000)⟩,
   ⟨areaIndex (0,3,8),true,(321933/1000000)⟩, ⟨areaIndex (0,2,7),true,(71761/500000)⟩, ⟨areaIndex (3,5,8),true,(57679/500000)⟩,
   ⟨areaIndex (4,5,7),true,(12397/100000)⟩, ⟨areaIndex (0,3,8),false,(162199/250000)⟩, ⟨areaIndex (0,7,8),true,(135933/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 35,[182, 164, 178, 1, 18],⟨areaIndex (3,5,8),true,(115373/1000000)⟩⟩, .regular ⟨.polynomial 31,[200, 10, 198, 32, 22, 176, 132],⟨areaIndex (0,4,7),true,(145307/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[184, 167, 5, 177, 183, 11, 135],⟨areaIndex (2,4,7),true,(109363/1000000)⟩⟩, .regular ⟨.polynomial 13,[202, 169, 185, 196, 24, 16, 165],⟨areaIndex (2,4,8),true,(69899/500000)⟩⟩,
   .regular ⟨.polynomial 32,[180, 21, 27, 172, 186, 169, 24],⟨areaIndex (5,7,9),true,(76837/500000)⟩⟩, .regular ⟨.polynomial 16,[201, 3, 180],⟨areaIndex (0,3,4),true,(331307/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[168, 202, 7],⟨areaIndex (0,5,7),false,(335561/500000)⟩⟩, .regular ⟨.polynomial 33,[200, 7, 173],⟨areaIndex (0,4,5),true,(147309/500000)⟩⟩,
   .regular ⟨.polynomial 36,[139, 186, 7],⟨areaIndex (2,3,8),false,(698627/1000000)⟩⟩, .regular ⟨.polynomial 34,[11, 23, 178],⟨areaIndex (2,3,8),true,(335847/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 188, 176],⟨areaIndex (2,4,5),true,(162899/500000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (0,1,3),false,(668693/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(668693/1000000)⟩, ⟨areaIndex (2,4,5),true,(162899/500000)⟩, ⟨areaIndex (2,3,8),true,(335847/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(698627/1000000)⟩, ⟨areaIndex (0,4,5),true,(147309/500000)⟩, ⟨areaIndex (0,5,7),false,(335561/500000)⟩,
   ⟨areaIndex (0,3,4),true,(331307/1000000)⟩, ⟨areaIndex (5,7,9),true,(76837/500000)⟩, ⟨areaIndex (2,4,8),true,(69899/500000)⟩,
   ⟨areaIndex (2,4,7),true,(109363/1000000)⟩, ⟨areaIndex (0,4,7),true,(145307/1000000)⟩, ⟨areaIndex (3,5,8),true,(115373/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 23,[4],⟨areaIndex (0,2,5),true,(147309/500000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,4),false,(337101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[176, 15, 26, 210, 213, 196],⟨areaIndex (2,3,7),true,(2073/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[177, 16, 27, 211, 2, 146],⟨areaIndex (2,5,7),false,(652771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[178, 17, 28, 212, 214, 197, 19],⟨areaIndex (2,7,9),true,(94549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[179, 16, 17, 23, 216, 4],⟨areaIndex (0,2,8),true,(2723/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[28, 187, 29, 214, 215, 17],⟨areaIndex (3,5,7),true,(116017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[180, 185, 19, 212, 26, 16, 24],⟨areaIndex (2,7,8),true,(13933/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[13, 184, 31, 20, 14, 196, 195],⟨areaIndex (3,4,8),true,(126023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 196, 18, 6, 8, 218, 13],⟨areaIndex (0,5,7),true,(179701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[8, 197, 19, 7, 4, 28, 215],⟨areaIndex (0,7,8),true,(136087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[154, 22, 201, 13, 222, 185],⟨areaIndex (0,3,8),false,(324339/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(324339/500000)⟩, ⟨areaIndex (0,7,8),true,(136087/1000000)⟩, ⟨areaIndex (0,5,7),true,(179701/500000)⟩,
   ⟨areaIndex (3,4,8),true,(126023/1000000)⟩, ⟨areaIndex (2,7,8),true,(13933/100000)⟩, ⟨areaIndex (3,5,7),true,(116017/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(2723/20000)⟩, ⟨areaIndex (2,7,9),true,(94549/1000000)⟩, ⟨areaIndex (2,5,7),false,(652771/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(2073/20000)⟩, ⟨areaIndex (2,3,4),false,(337101/500000)⟩, ⟨areaIndex (0,2,5),true,(147309/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[15, 193, 4, 9, 13, 200, 190],⟨areaIndex (4,5,7),true,(123989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 189, 5, 203, 207, 6],⟨areaIndex (3,5,8),true,(57701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[159, 21, 194, 7, 225, 13, 224],⟨areaIndex (0,2,7),true,(14357/100000)⟩⟩, .regular ⟨.polynomial 26,[223, 4, 196],⟨areaIndex (0,3,8),true,(322087/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[206, 8, 192],⟨areaIndex (2,5,7),true,(32533/100000)⟩⟩, .regular ⟨.polynomial 28,[231, 212, 229, 216, 17],⟨areaIndex (1,2,5),true,(109453/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[0, 211, 214, 212, 190],⟨areaIndex (2,5,9),true,(107667/1000000)⟩⟩, .regular ⟨.polynomial 3,[230, 12, 227, 213, 193],⟨areaIndex (2,3,7),true,(103651/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[229, 201, 228, 6, 8],⟨areaIndex (3,5,7),true,(58021/500000)⟩⟩, .regular ⟨.polynomial 29,[20, 7, 230, 211, 164],⟨areaIndex (0,5,8),true,(21729/200000)⟩⟩,
   .regular ⟨.polynomial 35,[216, 198, 212, 1, 18],⟨areaIndex (3,5,8),true,(57703/500000)⟩⟩, .regular ⟨.polynomial 31,[234, 10, 232, 32, 22, 210, 166],⟨areaIndex (0,4,7),true,(36333/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(36333/250000)⟩, ⟨areaIndex (3,5,8),true,(57703/500000)⟩, ⟨areaIndex (0,5,8),true,(21729/200000)⟩,
   ⟨areaIndex (3,5,7),true,(58021/500000)⟩, ⟨areaIndex (2,3,7),true,(103651/1000000)⟩, ⟨areaIndex (2,5,9),true,(107667/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(109453/1000000)⟩, ⟨areaIndex (2,5,7),true,(32533/100000)⟩, ⟨areaIndex (0,3,8),true,(322087/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(14357/100000)⟩, ⟨areaIndex (3,5,8),true,(57701/500000)⟩, ⟨areaIndex (4,5,7),true,(123989/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 12,[218, 201, 5, 211, 217, 11, 169],⟨areaIndex (2,4,7),true,(21873/200000)⟩⟩, .regular ⟨.polynomial 13,[236, 203, 219, 230, 24, 16, 199],⟨areaIndex (2,4,8),true,(139821/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[214, 21, 27, 206, 220, 203, 24],⟨areaIndex (5,7,9),true,(153713/1000000)⟩⟩, .regular ⟨.polynomial 16,[235, 3, 214],⟨areaIndex (0,3,4),true,(82833/250000)⟩⟩,
   .regular ⟨.polynomial 17,[202, 236, 7],⟨areaIndex (0,5,7),false,(134219/200000)⟩⟩, .regular ⟨.polynomial 33,[234, 7, 207],⟨areaIndex (0,4,5),true,(58929/200000)⟩⟩,
   .regular ⟨.polynomial 36,[173, 220, 7],⟨areaIndex (2,3,8),false,(349297/500000)⟩⟩, .regular ⟨.polynomial 34,[11, 23, 212],⟨areaIndex (2,3,8),true,(335981/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 222, 210],⟨areaIndex (2,4,5),true,(325821/1000000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (0,1,3),false,(167167/250000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (0,2,5),true,(58929/200000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,4),false,(674179/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(674179/1000000)⟩, ⟨areaIndex (0,2,5),true,(58929/200000)⟩, ⟨areaIndex (0,1,3),false,(167167/250000)⟩,
   ⟨areaIndex (2,4,5),true,(325821/1000000)⟩, ⟨areaIndex (2,3,8),true,(335981/1000000)⟩, ⟨areaIndex (2,3,8),false,(349297/500000)⟩,
   ⟨areaIndex (0,4,5),true,(58929/200000)⟩, ⟨areaIndex (0,5,7),false,(134219/200000)⟩, ⟨areaIndex (0,3,4),true,(82833/250000)⟩,
   ⟨areaIndex (5,7,9),true,(153713/1000000)⟩, ⟨areaIndex (2,4,8),true,(139821/1000000)⟩, ⟨areaIndex (2,4,7),true,(21873/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[210, 15, 26, 244, 247, 230],⟨areaIndex (2,3,7),true,(103657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[211, 16, 27, 245, 2, 180],⟨areaIndex (2,5,7),false,(652731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[212, 15, 16, 22, 249, 3],⟨areaIndex (0,2,8),true,(68109/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[27, 220, 28, 247, 248, 16],⟨areaIndex (3,5,7),true,(116043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[213, 218, 18, 245, 25, 15, 23],⟨areaIndex (2,7,8),true,(2787/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[12, 217, 30, 19, 13, 229, 228],⟨areaIndex (3,4,8),true,(126027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 229, 17, 5, 7, 251, 12],⟨areaIndex (0,5,7),true,(89857/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[7, 230, 18, 6, 4, 27, 248],⟨areaIndex (0,7,8),true,(34031/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[187, 21, 234, 12, 255, 218],⟨areaIndex (0,3,8),false,(648637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[14, 226, 4, 8, 12, 233, 223],⟨areaIndex (4,5,7),true,(61997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 222, 5, 236, 240, 6],⟨areaIndex (3,5,8),true,(115413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[192, 20, 227, 7, 258, 12, 257],⟨areaIndex (0,2,7),true,(7179/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(7179/50000)⟩, ⟨areaIndex (3,5,8),true,(115413/1000000)⟩, ⟨areaIndex (4,5,7),true,(61997/500000)⟩,
   ⟨areaIndex (0,3,8),false,(648637/1000000)⟩, ⟨areaIndex (0,7,8),true,(34031/250000)⟩, ⟨areaIndex (0,5,7),true,(89857/250000)⟩,
   ⟨areaIndex (3,4,8),true,(126027/1000000)⟩, ⟨areaIndex (2,7,8),true,(2787/20000)⟩, ⟨areaIndex (3,5,7),true,(116043/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(68109/500000)⟩, ⟨areaIndex (2,5,7),false,(652731/1000000)⟩, ⟨areaIndex (2,3,7),true,(103657/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 26,[256, 4, 229],⟨areaIndex (0,3,8),true,(80531/250000)⟩⟩, .regular ⟨.polynomial 27,[239, 8, 225],⟨areaIndex (2,5,7),true,(6507/20000)⟩⟩,
   .regular ⟨.polynomial 28,[264, 245, 262, 249, 16],⟨areaIndex (1,2,5),true,(109457/1000000)⟩⟩, .regular ⟨.polynomial 3,[262, 11, 259, 245, 225],⟨areaIndex (2,3,7),true,(51829/500000)⟩⟩,
   .regular ⟨.polynomial 5,[261, 233, 260, 5, 7],⟨areaIndex (3,5,7),true,(116051/1000000)⟩⟩, .regular ⟨.polynomial 29,[18, 6, 262, 243, 196],⟨areaIndex (0,5,8),true,(27163/250000)⟩⟩,
   .regular ⟨.polynomial 35,[248, 230, 244, 1, 16],⟨areaIndex (3,5,8),true,(57707/500000)⟩⟩, .regular ⟨.polynomial 31,[266, 9, 264, 30, 20, 242, 198],⟨areaIndex (0,4,7),true,(145337/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[250, 233, 37, 243, 249, 10, 201],⟨areaIndex (2,4,7),true,(54683/500000)⟩⟩, .regular ⟨.polynomial 13,[268, 235, 251, 262, 22, 15, 231],⟨areaIndex (2,4,8),true,(69913/500000)⟩⟩,
   .regular ⟨.polynomial 32,[246, 53, 25, 238, 252, 235, 22],⟨areaIndex (5,7,9),true,(76861/500000)⟩⟩, .regular ⟨.polynomial 16,[267, 3, 246],⟨areaIndex (0,3,4),true,(331337/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(331337/1000000)⟩, ⟨areaIndex (5,7,9),true,(76861/500000)⟩, ⟨areaIndex (2,4,8),true,(69913/500000)⟩,
   ⟨areaIndex (2,4,7),true,(54683/500000)⟩, ⟨areaIndex (0,4,7),true,(145337/1000000)⟩, ⟨areaIndex (3,5,8),true,(57707/500000)⟩,
   ⟨areaIndex (0,5,8),true,(27163/250000)⟩, ⟨areaIndex (3,5,7),true,(116051/1000000)⟩, ⟨areaIndex (2,3,7),true,(51829/500000)⟩,
   ⟨areaIndex (1,2,5),true,(109457/1000000)⟩, ⟨areaIndex (2,5,7),true,(6507/20000)⟩, ⟨areaIndex (0,3,8),true,(80531/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 17,[234, 268, 7],⟨areaIndex (0,5,7),false,(335543/500000)⟩⟩, .regular ⟨.polynomial 33,[266, 7, 239],⟨areaIndex (0,4,5),true,(73663/250000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 21, 243],⟨areaIndex (2,3,8),true,(42001/125000)⟩⟩, .regular ⟨.polynomial 20,[5, 253, 241],⟨areaIndex (2,4,5),true,(162913/500000)⟩⟩,
   .regular ⟨.polynomial 23,[2],⟨areaIndex (0,2,5),true,(73663/250000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (2,3,4),false,(337087/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[240, 13, 23, 274, 277, 260],⟨areaIndex (2,3,7),true,(5183/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[241, 14, 24, 275, 2, 210],⟨areaIndex (2,5,7),false,(652717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[242, 13, 14, 19, 279, 3],⟨areaIndex (0,2,8),true,(27247/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[242, 247, 15, 274, 21, 12, 19],⟨areaIndex (2,7,8),true,(69677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[9, 246, 26, 16, 10, 258, 257],⟨areaIndex (3,4,8),true,(126029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 258, 14, 4, 6, 280, 9],⟨areaIndex (0,5,7),true,(71887/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(71887/200000)⟩, ⟨areaIndex (3,4,8),true,(126029/1000000)⟩, ⟨areaIndex (2,7,8),true,(69677/500000)⟩,
   ⟨areaIndex (0,2,8),true,(27247/200000)⟩, ⟨areaIndex (2,5,7),false,(652717/1000000)⟩, ⟨areaIndex (2,3,7),true,(5183/50000)⟩,
   ⟨areaIndex (2,3,4),false,(337087/500000)⟩, ⟨areaIndex (0,2,5),true,(73663/250000)⟩, ⟨areaIndex (2,4,5),true,(162913/500000)⟩,
   ⟨areaIndex (2,3,8),true,(42001/125000)⟩, ⟨areaIndex (0,4,5),true,(73663/250000)⟩, ⟨areaIndex (0,5,7),false,(335543/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[6, 259, 15, 5, 3, 23, 277],⟨areaIndex (0,7,8),true,(136133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[216, 18, 263, 10, 284, 247],⟨areaIndex (0,3,8),false,(648627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 250, 4, 264, 268, 21],⟨areaIndex (3,5,8),true,(115417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[220, 16, 255, 22, 286, 10, 285],⟨areaIndex (0,2,7),true,(71791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[221, 17, 256, 23, 275, 25, 272],⟨areaIndex (1,2,7),true,(2967/31250)⟩⟩, .regular ⟨.polynomial 26,[285, 4, 258],⟨areaIndex (0,3,8),true,(322133/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[268, 8, 254],⟨areaIndex (2,5,7),true,(162677/500000)⟩⟩, .regular ⟨.polynomial 5,[288, 260, 287, 4, 5],⟨areaIndex (3,5,7),true,(58027/500000)⟩⟩,
   .regular ⟨.polynomial 29,[15, 5, 289, 270, 223],⟨areaIndex (0,5,8),true,(54327/500000)⟩⟩, .regular ⟨.polynomial 13,[292, 259, 275, 286, 16, 10, 255],⟨areaIndex (2,4,8),true,(34957/250000)⟩⟩,
   .regular ⟨.polynomial 14,[293, 23, 291, 77, 17, 262, 225],⟨areaIndex (0,7,9),true,(141541/1000000)⟩⟩, .regular ⟨.polynomial 32,[271, 78, 19, 263, 277, 260, 17],⟨areaIndex (5,7,9),true,(38431/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(38431/250000)⟩, ⟨areaIndex (0,7,9),true,(141541/1000000)⟩, ⟨areaIndex (2,4,8),true,(34957/250000)⟩,
   ⟨areaIndex (0,5,8),true,(54327/500000)⟩, ⟨areaIndex (3,5,7),true,(58027/500000)⟩, ⟨areaIndex (2,5,7),true,(162677/500000)⟩,
   ⟨areaIndex (0,3,8),true,(322133/1000000)⟩, ⟨areaIndex (1,2,7),true,(2967/31250)⟩, ⟨areaIndex (0,2,7),true,(71791/500000)⟩,
   ⟨areaIndex (3,5,8),true,(115417/1000000)⟩, ⟨areaIndex (0,3,8),false,(648627/1000000)⟩, ⟨areaIndex (0,7,8),true,(136133/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 33,[289, 3, 262],⟨areaIndex (0,4,5),true,(147327/500000)⟩⟩, .regular ⟨.polynomial 20,[3, 275, 263],⟨areaIndex (2,4,5),true,(81457/250000)⟩⟩,
   .regular ⟨.polynomial 23,[1],⟨areaIndex (0,2,5),true,(147327/500000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (2,3,4),false,(168543/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[262, 8, 16, 296, 299, 282],⟨areaIndex (2,3,7),true,(103661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[263, 9, 17, 297, 2, 232],⟨areaIndex (2,5,7),false,(652713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[264, 15, 9, 12, 301, 3],⟨areaIndex (0,2,8),true,(136239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[264, 269, 10, 296, 15, 34, 12],⟨areaIndex (2,7,8),true,(27871/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[265, 270, 11, 297, 9, 269, 8],⟨areaIndex (7,8,9),true,(6631/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[5, 280, 36, 4, 2, 15, 298],⟨areaIndex (0,7,8),true,(27227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 270, 2, 284, 288, 14],⟨areaIndex (3,5,8),true,(57709/500000)⟩⟩, .regular ⟨.polynomial 26,[303, 1, 276],⟨areaIndex (0,3,8),true,(64427/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(64427/200000)⟩, ⟨areaIndex (3,5,8),true,(57709/500000)⟩, ⟨areaIndex (0,7,8),true,(27227/200000)⟩,
   ⟨areaIndex (7,8,9),true,(6631/62500)⟩, ⟨areaIndex (2,7,8),true,(27871/200000)⟩, ⟨areaIndex (0,2,8),true,(136239/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(652713/1000000)⟩, ⟨areaIndex (2,3,7),true,(103661/1000000)⟩, ⟨areaIndex (2,3,4),false,(168543/250000)⟩,
   ⟨areaIndex (0,2,5),true,(147327/500000)⟩, ⟨areaIndex (2,4,5),true,(81457/250000)⟩, ⟨areaIndex (0,4,5),true,(147327/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 37,[7, 39, 283],⟨areaIndex (2,3,4),true,(306027/1000000)⟩⟩, .regular ⟨.polynomial 38,[278, 277, 4],⟨areaIndex (3,8,9),true,(4564/15625)⟩⟩,
   .regular ⟨.polynomial 29,[11, 3, 307, 288, 241],⟨areaIndex (0,5,8),true,(21731/200000)⟩⟩, .regular ⟨.polynomial 33,[304, 0, 277],⟨areaIndex (0,4,5),true,(58931/200000)⟩⟩,
   .regular ⟨.polynomial 23,[0],⟨areaIndex (0,2,5),true,(58931/200000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(693973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[14, 289, 45, 13, 1, 311, 2],⟨areaIndex (0,5,7),true,(359437/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(359437/1000000)⟩, ⟨areaIndex (2,4,5),false,(693973/1000000)⟩, ⟨areaIndex (0,2,5),true,(58931/200000)⟩,
   ⟨areaIndex (0,4,5),true,(58931/200000)⟩, ⟨areaIndex (0,5,8),true,(21731/200000)⟩, ⟨areaIndex (3,8,9),true,(4564/15625)⟩,
   ⟨areaIndex (2,3,4),true,(306027/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(58931/200000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(64427/200000)⟩, ⟨areaIndex (0,4,5),true,(58931/200000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(359437/1000000)⟩, ⟨areaIndex (0,5,8),true,(21731/200000)⟩,
   ⟨areaIndex (0,7,8),true,(27227/200000)⟩, ⟨areaIndex (0,7,9),true,(141541/1000000)⟩, ⟨areaIndex (1,2,7),true,(2967/31250)⟩,
   ⟨areaIndex (2,4,5),false,(693973/1000000)⟩, ⟨areaIndex (2,4,7),true,(54683/500000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,7),true,(58027/500000)⟩, ⟨areaIndex (3,5,8),true,(57709/500000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(4564/15625)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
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
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hsub : exported.all (state22.contains) = true := by decide +kernel
  intro e he
  exact hb23 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpmmStage0
