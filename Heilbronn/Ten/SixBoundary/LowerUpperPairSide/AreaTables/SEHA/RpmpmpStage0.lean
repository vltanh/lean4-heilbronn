module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpmpStage0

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
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) false, Bracket.fact (4,7,9) true,
   Bracket.fact (1,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation2 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 2 7 0 1 3 5

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 4 7 0 2 3 5

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 4 8 0 2 3 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,3,4,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,3,5,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,3,4,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def terms14 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (0,3,8) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (2,4,9) 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .fan (2,5,7) 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,3,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def terms27 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (2,3,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨0,2,3,5,8⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 9 0 2 3 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,4,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 5 0 4 8 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hbox hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 36, 16],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 32, 16],⟨areaIndex (0,3,8),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[41, 18, 38, 27, 5],⟨areaIndex (2,3,7),true,(24409/250000)⟩⟩, .regular ⟨.polynomial 3,[40, 17, 39, 18, 1],⟨areaIndex (3,5,7),true,(105441/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 29, 41, 32, 5],⟨areaIndex (0,2,5),true,(26073/200000)⟩⟩, .regular ⟨.polynomial 5,[42, 12, 36, 1, 4],⟨areaIndex (3,5,8),true,(26777/250000)⟩⟩,
   .regular ⟨.polynomial 6,[47, 27, 43, 33, 46, 3, 7],⟨areaIndex (0,2,7),true,(23389/200000)⟩⟩, .regular ⟨.polynomial 7,[46, 18, 44, 30, 2, 25, 7],⟨areaIndex (0,4,7),true,(101571/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 18, 33, 41, 3, 25, 11],⟨areaIndex (2,4,8),true,(111411/1000000)⟩⟩, .regular ⟨.polynomial 9,[45, 1, 27],⟨areaIndex (0,3,4),true,(287571/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 46, 6],⟨areaIndex (0,5,7),false,(21303/31250)⟩⟩, .regular ⟨.polynomial 11,[14, 42, 5],⟨areaIndex (0,3,8),false,(680029/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(680029/1000000)⟩, ⟨areaIndex (0,5,7),false,(21303/31250)⟩, ⟨areaIndex (0,3,4),true,(287571/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(111411/1000000)⟩, ⟨areaIndex (0,4,7),true,(101571/1000000)⟩, ⟨areaIndex (0,2,7),true,(23389/200000)⟩,
   ⟨areaIndex (3,5,8),true,(26777/250000)⟩, ⟨areaIndex (0,2,5),true,(26073/200000)⟩, ⟨areaIndex (3,5,7),true,(105441/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(24409/250000)⟩, ⟨areaIndex (0,3,8),false,(694137/1000000)⟩, ⟨areaIndex (0,5,7),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[9, 35, 30],⟨areaIndex (2,3,4),true,(70909/250000)⟩⟩, .regular ⟨.polynomial 13,[4, 33, 23],⟨areaIndex (2,4,5),true,(297411/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4],⟨areaIndex (0,1,3),false,(712429/1000000)⟩⟩, .regular ⟨.polynomial 15,[49],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 16,[35],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,3,4),false,(702589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[22, 36, 10, 54, 56, 42, 40],⟨areaIndex (2,7,9),true,(56689/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[22, 15, 51, 55, 58, 44],⟨areaIndex (2,3,7),true,(100887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[23, 16, 52, 56, 4, 3],⟨areaIndex (2,5,7),false,(334539/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[24, 15, 52, 56, 60, 5],⟨areaIndex (0,2,8),true,(56373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[10, 36, 52, 58, 59, 16],⟨areaIndex (3,5,7),true,(54779/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[25, 33, 54, 56, 62, 10, 48],⟨areaIndex (2,3,8),true,(292053/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(292053/1000000)⟩, ⟨areaIndex (3,5,7),true,(54779/500000)⟩, ⟨areaIndex (0,2,8),true,(56373/500000)⟩,
   ⟨areaIndex (2,5,7),false,(334539/500000)⟩, ⟨areaIndex (2,3,7),true,(100887/1000000)⟩, ⟨areaIndex (2,7,9),true,(56689/500000)⟩,
   ⟨areaIndex (2,3,4),false,(702589/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),false,(712429/1000000)⟩, ⟨areaIndex (2,4,5),true,(297411/1000000)⟩, ⟨areaIndex (2,3,4),true,(70909/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[26, 34, 55, 57, 17, 47, 45],⟨areaIndex (2,7,8),true,(118163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[14, 32, 55, 56, 15, 44, 43],⟨areaIndex (3,4,8),true,(14943/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[15, 33, 56, 57, 63, 3],⟨areaIndex (3,5,8),true,(13703/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[9, 45, 50, 7, 11, 64, 61],⟨areaIndex (0,5,7),true,(83483/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[10, 46, 51, 8, 6, 63, 61],⟨areaIndex (0,7,8),true,(60117/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[12, 2, 49, 5, 68, 32],⟨areaIndex (0,3,8),false,(327857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[13, 3, 50, 6, 13],⟨areaIndex (2,3,8),false,(88047/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 45, 6, 11, 17, 50, 41],⟨areaIndex (4,5,7),true,(29997/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 39, 7, 52, 57, 9],⟨areaIndex (3,5,8),true,(27923/250000)⟩⟩, .regular ⟨.polynomial 0,[36, 69, 10],⟨areaIndex (0,5,7),false,(677579/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[70, 5, 48],⟨areaIndex (0,3,8),true,(153117/500000)⟩⟩, .regular ⟨.polynomial 19,[58, 16, 44],⟨areaIndex (2,4,9),true,(149689/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(149689/500000)⟩, ⟨areaIndex (0,3,8),true,(153117/500000)⟩, ⟨areaIndex (0,5,7),false,(677579/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(27923/250000)⟩, ⟨areaIndex (4,5,7),true,(29997/250000)⟩, ⟨areaIndex (2,3,8),false,(88047/125000)⟩,
   ⟨areaIndex (0,3,8),false,(327857/500000)⟩, ⟨areaIndex (0,7,8),true,(60117/500000)⟩, ⟨areaIndex (0,5,7),true,(83483/250000)⟩,
   ⟨areaIndex (3,5,8),true,(13703/125000)⟩, ⟨areaIndex (3,4,8),true,(14943/125000)⟩, ⟨areaIndex (2,7,8),true,(118163/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 20,[56, 11, 43],⟨areaIndex (2,5,7),true,(304163/1000000)⟩⟩, .regular ⟨.polynomial 21,[79, 63, 77, 66, 22],⟨areaIndex (1,2,5),true,(51367/500000)⟩⟩,
   .regular ⟨.polynomial 2,[77, 15, 74, 63, 41],⟨areaIndex (2,3,7),true,(101963/1000000)⟩⟩, .regular ⟨.polynomial 3,[76, 53, 75, 6, 9],⟨areaIndex (3,5,7),true,(114271/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[24, 7, 77, 60, 23],⟨areaIndex (0,5,8),true,(105517/1000000)⟩⟩, .regular ⟨.polynomial 5,[78, 48, 0, 1, 7],⟨areaIndex (3,5,8),true,(14131/125000)⟩⟩,
   .regular ⟨.polynomial 6,[83, 5, 79, 69, 82, 3, 43],⟨areaIndex (0,2,7),true,(15149/125000)⟩⟩, .regular ⟨.polynomial 7,[82, 11, 80, 66, 27, 61, 26],⟨areaIndex (0,4,7),true,(32549/250000)⟩⟩,
   .regular ⟨.polynomial 8,[83, 54, 69, 77, 28, 18, 47],⟨areaIndex (2,4,8),true,(135531/1000000)⟩⟩, .regular ⟨.polynomial 9,[81, 1, 63],⟨areaIndex (0,3,4),true,(79049/250000)⟩⟩,
   .regular ⟨.polynomial 10,[49, 82, 6],⟨areaIndex (0,5,7),false,(336433/500000)⟩⟩, .regular ⟨.polynomial 23,[80, 6, 57],⟨areaIndex (0,4,5),true,(291517/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(291517/1000000)⟩, ⟨areaIndex (0,5,7),false,(336433/500000)⟩, ⟨areaIndex (0,3,4),true,(79049/250000)⟩,
   ⟨areaIndex (2,4,8),true,(135531/1000000)⟩, ⟨areaIndex (0,4,7),true,(32549/250000)⟩, ⟨areaIndex (0,2,7),true,(15149/125000)⟩,
   ⟨areaIndex (3,5,8),true,(14131/125000)⟩, ⟨areaIndex (0,5,8),true,(105517/1000000)⟩, ⟨areaIndex (3,5,7),true,(114271/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(101963/1000000)⟩, ⟨areaIndex (1,2,5),true,(51367/500000)⟩, ⟨areaIndex (2,5,7),true,(304163/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 24,[9, 23, 62],⟨areaIndex (2,3,8),true,(156563/500000)⟩⟩, .regular ⟨.polynomial 13,[4, 69, 59],⟨areaIndex (2,4,5),true,(321531/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4],⟨areaIndex (0,1,3),false,(170951/250000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (0,2,5),true,(291517/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,4),false,(678469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[57, 71, 9, 89, 91, 77, 17],⟨areaIndex (2,7,9),true,(115611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,2, false⟩,[57, 14, 26, 90, 96, 83, 16],⟨areaIndex (1,2,7),true,(23507/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[58, 15, 27, 91, 94, 80],⟨areaIndex (2,3,7),true,(20639/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[59, 16, 28, 92, 4, 39],⟨areaIndex (2,5,7),false,(131111/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[60, 15, 16, 22, 96, 5],⟨areaIndex (0,2,8),true,(25801/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[28, 72, 29, 94, 95, 16],⟨areaIndex (3,5,7),true,(114463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[61, 69, 18, 92, 16, 82, 22],⟨areaIndex (2,7,8),true,(15211/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(15211/125000)⟩, ⟨areaIndex (3,5,7),true,(114463/1000000)⟩, ⟨areaIndex (0,2,8),true,(25801/200000)⟩,
   ⟨areaIndex (2,5,7),false,(131111/200000)⟩, ⟨areaIndex (2,3,7),true,(20639/200000)⟩, ⟨areaIndex (1,2,7),true,(23507/250000)⟩,
   ⟨areaIndex (2,7,9),true,(115611/1000000)⟩, ⟨areaIndex (2,3,4),false,(678469/1000000)⟩, ⟨areaIndex (0,2,5),true,(291517/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(170951/250000)⟩, ⟨areaIndex (2,4,5),true,(321531/1000000)⟩, ⟨areaIndex (2,3,8),true,(156563/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[13, 67, 31, 19, 14, 79, 78],⟨areaIndex (3,4,8),true,(15481/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[14, 68, 32, 20, 98, 2],⟨areaIndex (3,5,8),true,(11387/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[9, 80, 85, 6, 10, 99, 14],⟨areaIndex (0,5,7),true,(173343/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[10, 81, 86, 7, 5, 28, 96],⟨areaIndex (0,7,8),true,(31791/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[47, 2, 84, 15, 103, 67],⟨areaIndex (0,3,8),false,(650517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[48, 3, 85, 16, 48],⟨areaIndex (2,3,8),false,(70013/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 80, 6, 10, 16, 85, 76],⟨areaIndex (4,5,7),true,(30839/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 74, 7, 87, 92, 8],⟨areaIndex (3,5,8),true,(28673/250000)⟩⟩,
   .regular ⟨.polynomial 18,[104, 4, 82],⟨areaIndex (0,3,8),true,(78291/250000)⟩⟩, .regular ⟨.polynomial 19,[92, 15, 78],⟨areaIndex (2,4,9),true,(301611/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[90, 10, 77],⟨areaIndex (2,5,7),true,(38461/125000)⟩⟩, .regular ⟨.polynomial 21,[113, 97, 111, 100, 20],⟨areaIndex (1,2,5),true,(21407/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(21407/200000)⟩, ⟨areaIndex (2,5,7),true,(38461/125000)⟩, ⟨areaIndex (2,4,9),true,(301611/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(78291/250000)⟩, ⟨areaIndex (3,5,8),true,(28673/250000)⟩, ⟨areaIndex (4,5,7),true,(30839/250000)⟩,
   ⟨areaIndex (2,3,8),false,(70013/100000)⟩, ⟨areaIndex (0,3,8),false,(650517/1000000)⟩, ⟨areaIndex (0,7,8),true,(31791/250000)⟩,
   ⟨areaIndex (0,5,7),true,(173343/500000)⟩, ⟨areaIndex (3,5,8),true,(11387/100000)⟩, ⟨areaIndex (3,4,8),true,(15481/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 2,[111, 13, 108, 97, 75],⟨areaIndex (2,3,7),true,(20649/200000)⟩⟩, .regular ⟨.polynomial 3,[110, 87, 109, 5, 8],⟨areaIndex (3,5,7),true,(115613/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[22, 6, 111, 94, 57],⟨areaIndex (0,5,8),true,(54011/500000)⟩⟩, .regular ⟨.polynomial 25,[100, 82, 95, 1, 18],⟨areaIndex (3,5,8),true,(22971/200000)⟩⟩,
   .regular ⟨.polynomial 6,[117, 5, 113, 21, 116, 3, 77],⟨areaIndex (0,2,7),true,(30643/250000)⟩⟩, .regular ⟨.polynomial 7,[116, 10, 114, 100, 25, 95, 60],⟨areaIndex (0,4,7),true,(132333/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[117, 88, 103, 111, 26, 17, 81],⟨areaIndex (2,4,8),true,(4333/31250)⟩⟩, .regular ⟨.polynomial 9,[115, 1, 97],⟨areaIndex (0,3,4),true,(318333/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[83, 116, 6],⟨areaIndex (0,5,7),false,(167881/250000)⟩⟩, .regular ⟨.polynomial 23,[114, 6, 91],⟨areaIndex (0,4,5),true,(147011/500000)⟩⟩,
   .regular ⟨.polynomial 26,[65, 102, 6],⟨areaIndex (2,3,8),false,(139829/200000)⟩⟩, .regular ⟨.polynomial 24,[10, 23, 97],⟨areaIndex (2,3,8),true,(317933/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(317933/1000000)⟩, ⟨areaIndex (2,3,8),false,(139829/200000)⟩, ⟨areaIndex (0,4,5),true,(147011/500000)⟩,
   ⟨areaIndex (0,5,7),false,(167881/250000)⟩, ⟨areaIndex (0,3,4),true,(318333/1000000)⟩, ⟨areaIndex (2,4,8),true,(4333/31250)⟩,
   ⟨areaIndex (0,4,7),true,(132333/1000000)⟩, ⟨areaIndex (0,2,7),true,(30643/250000)⟩, ⟨areaIndex (3,5,8),true,(22971/200000)⟩,
   ⟨areaIndex (0,5,8),true,(54011/500000)⟩, ⟨areaIndex (3,5,7),true,(115613/1000000)⟩, ⟨areaIndex (2,3,7),true,(20649/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 13,[5, 104, 94],⟨areaIndex (2,4,5),true,(20291/62500)⟩⟩, .regular ⟨.polynomial 14,[5],⟨areaIndex (0,1,3),false,(681667/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4],⟨areaIndex (0,2,5),true,(147011/500000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,4),false,(42209/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[92, 106, 10, 124, 126, 112, 18],⟨areaIndex (2,7,9),true,(23171/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,2, false⟩,[92, 15, 26, 125, 131, 118, 17],⟨areaIndex (1,2,7),true,(94483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[93, 16, 27, 126, 129, 115],⟨areaIndex (2,3,7),true,(20709/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[94, 17, 28, 127, 4, 74],⟨areaIndex (2,5,7),false,(326699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[95, 16, 17, 23, 131, 5],⟨areaIndex (0,2,8),true,(132847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[28, 107, 29, 129, 130, 17],⟨areaIndex (3,5,7),true,(28909/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[96, 104, 19, 127, 17, 117, 23],⟨areaIndex (2,7,8),true,(30569/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[14, 102, 31, 20, 15, 114, 113],⟨areaIndex (3,4,8),true,(62103/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(62103/500000)⟩, ⟨areaIndex (2,7,8),true,(30569/250000)⟩, ⟨areaIndex (3,5,7),true,(28909/250000)⟩,
   ⟨areaIndex (0,2,8),true,(132847/1000000)⟩, ⟨areaIndex (2,5,7),false,(326699/500000)⟩, ⟨areaIndex (2,3,7),true,(20709/200000)⟩,
   ⟨areaIndex (1,2,7),true,(94483/1000000)⟩, ⟨areaIndex (2,7,9),true,(23171/200000)⟩, ⟨areaIndex (2,3,4),false,(42209/62500)⟩,
   ⟨areaIndex (0,2,5),true,(147011/500000)⟩, ⟨areaIndex (0,1,3),false,(681667/1000000)⟩, ⟨areaIndex (2,4,5),true,(20291/62500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[8, 114, 119, 5, 9, 133, 14],⟨areaIndex (0,5,7),true,(174551/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[9, 115, 120, 6, 4, 28, 130],⟨areaIndex (0,7,8),true,(25761/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[81, 22, 118, 14, 137, 101],⟨areaIndex (0,3,8),false,(20291/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[16, 113, 4, 8, 14, 118, 109],⟨areaIndex (4,5,7),true,(61907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 107, 5, 120, 125, 6],⟨areaIndex (3,5,8),true,(115237/1000000)⟩⟩, .regular ⟨.polynomial 18,[137, 3, 115],⟨areaIndex (0,3,8),true,(62961/200000)⟩⟩,
   .regular ⟨.polynomial 19,[125, 13, 111],⟨areaIndex (2,4,9),true,(60371/200000)⟩⟩, .regular ⟨.polynomial 20,[123, 8, 110],⟨areaIndex (2,5,7),true,(77069/250000)⟩⟩,
   .regular ⟨.polynomial 21,[146, 130, 144, 133, 18],⟨areaIndex (1,2,5),true,(10737/100000)⟩⟩, .regular ⟨.polynomial 2,[144, 11, 141, 130, 108],⟨areaIndex (2,3,7),true,(103551/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[143, 120, 142, 5, 7],⟨areaIndex (3,5,7),true,(23181/200000)⟩⟩, .regular ⟨.polynomial 22,[20, 6, 144, 127, 90],⟨areaIndex (0,5,8),true,(27129/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(27129/250000)⟩, ⟨areaIndex (3,5,7),true,(23181/200000)⟩, ⟨areaIndex (2,3,7),true,(103551/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(10737/100000)⟩, ⟨areaIndex (2,5,7),true,(77069/250000)⟩, ⟨areaIndex (2,4,9),true,(60371/200000)⟩,
   ⟨areaIndex (0,3,8),true,(62961/200000)⟩, ⟨areaIndex (3,5,8),true,(115237/1000000)⟩, ⟨areaIndex (4,5,7),true,(61907/500000)⟩,
   ⟨areaIndex (0,3,8),false,(20291/31250)⟩, ⟨areaIndex (0,7,8),true,(25761/200000)⟩, ⟨areaIndex (0,5,7),true,(174551/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 25,[133, 115, 128, 1, 16],⟨areaIndex (3,5,8),true,(28819/250000)⟩⟩, .regular ⟨.polynomial 6,[150, 5, 146, 19, 149, 3, 110],⟨areaIndex (0,2,7),true,(123009/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[149, 10, 147, 133, 23, 128, 93],⟨areaIndex (0,4,7),true,(66353/500000)⟩⟩, .regular ⟨.polynomial 8,[150, 121, 136, 144, 24, 15, 114],⟨areaIndex (2,4,8),true,(17391/125000)⟩⟩,
   .regular ⟨.polynomial 9,[148, 1, 130],⟨areaIndex (0,3,4),true,(159353/500000)⟩⟩, .regular ⟨.polynomial 10,[116, 149, 6],⟨areaIndex (0,5,7),false,(10488/15625)⟩⟩,
   .regular ⟨.polynomial 23,[147, 6, 124],⟨areaIndex (0,4,5),true,(73629/250000)⟩⟩, .regular ⟨.polynomial 26,[98, 135, 6],⟨areaIndex (2,3,8),false,(174681/250000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 21, 130],⟨areaIndex (2,3,8),true,(318827/1000000)⟩⟩, .regular ⟨.polynomial 13,[5, 137, 127],⟨areaIndex (2,4,5),true,(40641/125000)⟩⟩,
   .regular ⟨.polynomial 14,[5],⟨areaIndex (0,1,3),false,(340647/500000)⟩⟩, .regular ⟨.polynomial 15,[4],⟨areaIndex (0,2,5),true,(73629/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(73629/250000)⟩, ⟨areaIndex (0,1,3),false,(340647/500000)⟩, ⟨areaIndex (2,4,5),true,(40641/125000)⟩,
   ⟨areaIndex (2,3,8),true,(318827/1000000)⟩, ⟨areaIndex (2,3,8),false,(174681/250000)⟩, ⟨areaIndex (0,4,5),true,(73629/250000)⟩,
   ⟨areaIndex (0,5,7),false,(10488/15625)⟩, ⟨areaIndex (0,3,4),true,(159353/500000)⟩, ⟨areaIndex (2,4,8),true,(17391/125000)⟩,
   ⟨areaIndex (0,4,7),true,(66353/500000)⟩, ⟨areaIndex (0,2,7),true,(123009/1000000)⟩, ⟨areaIndex (3,5,8),true,(28819/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,4),false,(84359/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[125, 139, 10, 157, 159, 145, 18],⟨areaIndex (2,7,9),true,(57941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,2, false⟩,[125, 15, 25, 158, 164, 151, 17],⟨areaIndex (1,2,7),true,(47259/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[126, 16, 26, 159, 162, 148],⟨areaIndex (2,3,7),true,(51811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[127, 17, 27, 160, 4, 107],⟨areaIndex (2,5,7),false,(130587/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[128, 16, 17, 23, 164, 5],⟨areaIndex (0,2,8),true,(1337/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[27, 140, 28, 162, 163, 17],⟨areaIndex (3,5,7),true,(115911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[129, 137, 19, 160, 17, 150, 23],⟨areaIndex (2,7,8),true,(122399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[14, 135, 30, 20, 15, 147, 146],⟨areaIndex (3,4,8),true,(124271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[8, 147, 152, 5, 9, 166, 14],⟨areaIndex (0,5,7),true,(174783/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[9, 148, 153, 6, 4, 28, 163],⟨areaIndex (0,7,8),true,(64587/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[114, 22, 151, 14, 170, 134],⟨areaIndex (0,3,8),false,(162199/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(162199/250000)⟩, ⟨areaIndex (0,7,8),true,(64587/500000)⟩, ⟨areaIndex (0,5,7),true,(174783/500000)⟩,
   ⟨areaIndex (3,4,8),true,(124271/1000000)⟩, ⟨areaIndex (2,7,8),true,(122399/1000000)⟩, ⟨areaIndex (3,5,7),true,(115911/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(1337/10000)⟩, ⟨areaIndex (2,5,7),false,(130587/200000)⟩, ⟨areaIndex (2,3,7),true,(51811/500000)⟩,
   ⟨areaIndex (1,2,7),true,(47259/500000)⟩, ⟨areaIndex (2,7,9),true,(57941/500000)⟩, ⟨areaIndex (2,3,4),false,(84359/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[16, 146, 4, 8, 14, 151, 142],⟨areaIndex (4,5,7),true,(15487/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 140, 5, 153, 158, 6],⟨areaIndex (3,5,8),true,(57679/500000)⟩⟩,
   .regular ⟨.polynomial 18,[170, 3, 148],⟨areaIndex (0,3,8),true,(157587/500000)⟩⟩, .regular ⟨.polynomial 19,[158, 13, 144],⟨areaIndex (2,4,9),true,(150941/500000)⟩⟩,
   .regular ⟨.polynomial 20,[156, 8, 143],⟨areaIndex (2,5,7),true,(308399/1000000)⟩⟩, .regular ⟨.polynomial 21,[179, 163, 177, 166, 18],⟨areaIndex (1,2,5),true,(107429/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[177, 11, 174, 163, 141],⟨areaIndex (2,3,7),true,(103623/1000000)⟩⟩, .regular ⟨.polynomial 3,[176, 153, 175, 5, 7],⟨areaIndex (3,5,7),true,(23203/200000)⟩⟩,
   .regular ⟨.polynomial 22,[20, 6, 177, 160, 123],⟨areaIndex (0,5,8),true,(54309/500000)⟩⟩, .regular ⟨.polynomial 25,[166, 148, 161, 1, 16],⟨areaIndex (3,5,8),true,(115373/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[183, 5, 179, 19, 182, 3, 143],⟨areaIndex (0,2,7),true,(123059/1000000)⟩⟩, .regular ⟨.polynomial 7,[182, 10, 180, 166, 23, 161, 126],⟨areaIndex (0,4,7),true,(66389/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(66389/500000)⟩, ⟨areaIndex (0,2,7),true,(123059/1000000)⟩, ⟨areaIndex (3,5,8),true,(115373/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(54309/500000)⟩, ⟨areaIndex (3,5,7),true,(23203/200000)⟩, ⟨areaIndex (2,3,7),true,(103623/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(107429/1000000)⟩, ⟨areaIndex (2,5,7),true,(308399/1000000)⟩, ⟨areaIndex (2,4,9),true,(150941/500000)⟩,
   ⟨areaIndex (0,3,8),true,(157587/500000)⟩, ⟨areaIndex (3,5,8),true,(57679/500000)⟩, ⟨areaIndex (4,5,7),true,(15487/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 8,[183, 154, 169, 177, 24, 15, 147],⟨areaIndex (2,4,8),true,(6961/50000)⟩⟩, .regular ⟨.polynomial 9,[181, 1, 163],⟨areaIndex (0,3,4),true,(159389/500000)⟩⟩,
   .regular ⟨.polynomial 10,[149, 182, 6],⟨areaIndex (0,5,7),false,(335561/500000)⟩⟩, .regular ⟨.polynomial 23,[180, 6, 157],⟨areaIndex (0,4,5),true,(147309/500000)⟩⟩,
   .regular ⟨.polynomial 26,[131, 168, 6],⟨areaIndex (2,3,8),false,(698627/1000000)⟩⟩, .regular ⟨.polynomial 24,[10, 21, 163],⟨areaIndex (2,3,8),true,(159511/500000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 170, 160],⟨areaIndex (2,4,5),true,(16261/50000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (0,2,5),true,(147309/500000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (2,3,4),false,(33739/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[157, 171, 9, 189, 191, 177, 17],⟨areaIndex (2,7,9),true,(23177/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,2, false⟩,[157, 14, 24, 190, 196, 183, 16],⟨areaIndex (1,2,7),true,(23631/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[158, 15, 25, 191, 194, 180],⟨areaIndex (2,3,7),true,(2073/20000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(2073/20000)⟩, ⟨areaIndex (1,2,7),true,(23631/250000)⟩, ⟨areaIndex (2,7,9),true,(23177/200000)⟩,
   ⟨areaIndex (2,3,4),false,(33739/50000)⟩, ⟨areaIndex (0,2,5),true,(147309/500000)⟩, ⟨areaIndex (2,4,5),true,(16261/50000)⟩,
   ⟨areaIndex (2,3,8),true,(159511/500000)⟩, ⟨areaIndex (2,3,8),false,(698627/1000000)⟩, ⟨areaIndex (0,4,5),true,(147309/500000)⟩,
   ⟨areaIndex (0,5,7),false,(335561/500000)⟩, ⟨areaIndex (0,3,4),true,(159389/500000)⟩, ⟨areaIndex (2,4,8),true,(6961/50000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[159, 16, 26, 192, 4, 139],⟨areaIndex (2,5,7),false,(652771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[160, 15, 16, 22, 196, 5],⟨areaIndex (0,2,8),true,(133887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[26, 172, 27, 194, 195, 16],⟨areaIndex (3,5,7),true,(116017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[161, 169, 18, 192, 16, 182, 22],⟨areaIndex (2,7,8),true,(6121/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[13, 167, 29, 19, 14, 179, 178],⟨areaIndex (3,4,8),true,(62143/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[8, 179, 184, 5, 9, 198, 13],⟨areaIndex (0,5,7),true,(349661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[9, 180, 185, 6, 4, 27, 195],⟨areaIndex (0,7,8),true,(25851/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[146, 21, 183, 13, 202, 166],⟨areaIndex (0,3,8),false,(324339/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[15, 178, 4, 8, 13, 183, 174],⟨areaIndex (4,5,7),true,(15489/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 172, 5, 185, 190, 6],⟨areaIndex (3,5,8),true,(57701/500000)⟩⟩,
   .regular ⟨.polynomial 18,[202, 3, 180],⟨areaIndex (0,3,8),true,(63051/200000)⟩⟩, .regular ⟨.polynomial 19,[190, 13, 176],⟨areaIndex (2,4,9),true,(60377/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(60377/200000)⟩, ⟨areaIndex (0,3,8),true,(63051/200000)⟩, ⟨areaIndex (3,5,8),true,(57701/500000)⟩,
   ⟨areaIndex (4,5,7),true,(15489/125000)⟩, ⟨areaIndex (0,3,8),false,(324339/500000)⟩, ⟨areaIndex (0,7,8),true,(25851/200000)⟩,
   ⟨areaIndex (0,5,7),true,(349661/1000000)⟩, ⟨areaIndex (3,4,8),true,(62143/500000)⟩, ⟨areaIndex (2,7,8),true,(6121/50000)⟩,
   ⟨areaIndex (3,5,7),true,(116017/1000000)⟩, ⟨areaIndex (0,2,8),true,(133887/1000000)⟩, ⟨areaIndex (2,5,7),false,(652771/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 20,[188, 8, 175],⟨areaIndex (2,5,7),true,(15421/50000)⟩⟩, .regular ⟨.polynomial 2,[208, 10, 205, 194, 172],⟨areaIndex (2,3,7),true,(103651/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[207, 184, 206, 4, 6],⟨areaIndex (3,5,7),true,(58021/500000)⟩⟩, .regular ⟨.polynomial 22,[19, 5, 208, 191, 154],⟨areaIndex (0,5,8),true,(21729/200000)⟩⟩,
   .regular ⟨.polynomial 25,[197, 179, 192, 1, 15],⟨areaIndex (3,5,8),true,(57703/500000)⟩⟩, .regular ⟨.polynomial 6,[214, 4, 210, 18, 213, 3, 174],⟨areaIndex (0,2,7),true,(123069/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[213, 9, 211, 197, 22, 192, 157],⟨areaIndex (0,4,7),true,(16599/125000)⟩⟩, .regular ⟨.polynomial 8,[214, 185, 200, 208, 23, 14, 178],⟨areaIndex (2,4,8),true,(139239/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[212, 1, 194],⟨areaIndex (0,3,4),true,(39849/125000)⟩⟩, .regular ⟨.polynomial 10,[180, 213, 6],⟨areaIndex (0,5,7),false,(134219/200000)⟩⟩,
   .regular ⟨.polynomial 23,[211, 6, 188],⟨areaIndex (0,4,5),true,(58929/200000)⟩⟩, .regular ⟨.polynomial 26,[162, 199, 6],⟨areaIndex (2,3,8),false,(349297/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(349297/500000)⟩, ⟨areaIndex (0,4,5),true,(58929/200000)⟩, ⟨areaIndex (0,5,7),false,(134219/200000)⟩,
   ⟨areaIndex (0,3,4),true,(39849/125000)⟩, ⟨areaIndex (2,4,8),true,(139239/1000000)⟩, ⟨areaIndex (0,4,7),true,(16599/125000)⟩,
   ⟨areaIndex (0,2,7),true,(123069/1000000)⟩, ⟨areaIndex (3,5,8),true,(57703/500000)⟩, ⟨areaIndex (0,5,8),true,(21729/200000)⟩,
   ⟨areaIndex (3,5,7),true,(58021/500000)⟩, ⟨areaIndex (2,3,7),true,(103651/1000000)⟩, ⟨areaIndex (2,5,7),true,(15421/50000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 24,[10, 20, 194],⟨areaIndex (2,3,8),true,(319071/1000000)⟩⟩, .regular ⟨.polynomial 13,[5, 201, 191],⟨areaIndex (2,4,5),true,(325239/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[5],⟨areaIndex (0,1,3),false,(85151/125000)⟩⟩, .regular ⟨.polynomial 27,[15],⟨areaIndex (2,4,5),false,(139623/200000)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (0,2,5),true,(58929/200000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,3,4),false,(674761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[189, 15, 24, 222, 225, 211],⟨areaIndex (2,3,7),true,(103657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[190, 16, 25, 223, 2, 170],⟨areaIndex (2,5,7),false,(652731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[191, 15, 16, 21, 227, 3],⟨areaIndex (0,2,8),true,(133931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[25, 203, 26, 225, 226, 16],⟨areaIndex (3,5,7),true,(116043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[192, 200, 18, 223, 16, 213, 21],⟨areaIndex (2,7,8),true,(15303/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[13, 198, 28, 19, 14, 210, 209],⟨areaIndex (3,4,8),true,(12429/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(12429/100000)⟩, ⟨areaIndex (2,7,8),true,(15303/125000)⟩, ⟨areaIndex (3,5,7),true,(116043/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(133931/1000000)⟩, ⟨areaIndex (2,5,7),false,(652731/1000000)⟩, ⟨areaIndex (2,3,7),true,(103657/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(674761/1000000)⟩, ⟨areaIndex (0,2,5),true,(58929/200000)⟩, ⟨areaIndex (2,4,5),false,(139623/200000)⟩,
   ⟨areaIndex (0,1,3),false,(85151/125000)⟩, ⟨areaIndex (2,4,5),true,(325239/1000000)⟩, ⟨areaIndex (2,3,8),true,(319071/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 210, 215, 5, 7, 229, 13],⟨areaIndex (0,5,7),true,(174843/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[7, 211, 216, 6, 4, 26, 226],⟨areaIndex (0,7,8),true,(64637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[177, 21, 214, 13, 233, 197],⟨areaIndex (0,3,8),false,(648637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[15, 209, 4, 8, 13, 214, 205],⟨areaIndex (4,5,7),true,(30979/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 203, 5, 216, 221, 6],⟨areaIndex (3,5,8),true,(115413/1000000)⟩⟩, .regular ⟨.polynomial 18,[233, 3, 211],⟨areaIndex (0,3,8),true,(157637/500000)⟩⟩,
   .regular ⟨.polynomial 20,[218, 7, 205],⟨areaIndex (2,5,7),true,(38553/125000)⟩⟩, .regular ⟨.polynomial 21,[241, 225, 239, 228, 16],⟨areaIndex (1,2,5),true,(53721/500000)⟩⟩,
   .regular ⟨.polynomial 2,[239, 10, 236, 225, 203],⟨areaIndex (2,3,7),true,(51829/500000)⟩⟩, .regular ⟨.polynomial 3,[238, 215, 237, 4, 6],⟨areaIndex (3,5,7),true,(116051/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 5, 239, 222, 185],⟨areaIndex (0,5,8),true,(27163/250000)⟩⟩, .regular ⟨.polynomial 25,[228, 210, 223, 1, 15],⟨areaIndex (3,5,8),true,(57707/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(57707/500000)⟩, ⟨areaIndex (0,5,8),true,(27163/250000)⟩, ⟨areaIndex (3,5,7),true,(116051/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(51829/500000)⟩, ⟨areaIndex (1,2,5),true,(53721/500000)⟩, ⟨areaIndex (2,5,7),true,(38553/125000)⟩,
   ⟨areaIndex (0,3,8),true,(157637/500000)⟩, ⟨areaIndex (3,5,8),true,(115413/1000000)⟩, ⟨areaIndex (4,5,7),true,(30979/250000)⟩,
   ⟨areaIndex (0,3,8),false,(648637/1000000)⟩, ⟨areaIndex (0,7,8),true,(64637/500000)⟩, ⟨areaIndex (0,5,7),true,(174843/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 7,[243, 8, 241, 227, 19, 222, 187],⟨areaIndex (0,4,7),true,(33199/250000)⟩⟩, .regular ⟨.polynomial 8,[244, 215, 230, 238, 20, 13, 208],⟨areaIndex (2,4,8),true,(34811/250000)⟩⟩,
   .regular ⟨.polynomial 9,[242, 1, 224],⟨areaIndex (0,3,4),true,(79699/250000)⟩⟩, .regular ⟨.polynomial 10,[210, 243, 5],⟨areaIndex (0,5,7),false,(335543/500000)⟩⟩,
   .regular ⟨.polynomial 23,[241, 5, 218],⟨areaIndex (0,4,5),true,(73663/250000)⟩⟩, .regular ⟨.polynomial 26,[192, 229, 5],⟨areaIndex (2,3,8),false,(349293/500000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 19, 224],⟨areaIndex (2,3,8),true,(159541/500000)⟩⟩, .regular ⟨.polynomial 13,[5, 231, 221],⟨areaIndex (2,4,5),true,(81311/250000)⟩⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (0,2,5),true,(73663/250000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (2,3,4),false,(168689/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,2, false⟩,[217, 12, 21, 250, 256, 243, 14],⟨areaIndex (1,2,7),true,(47263/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[218, 13, 22, 251, 254, 240],⟨areaIndex (2,3,7),true,(5183/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(5183/50000)⟩, ⟨areaIndex (1,2,7),true,(47263/500000)⟩, ⟨areaIndex (2,3,4),false,(168689/250000)⟩,
   ⟨areaIndex (0,2,5),true,(73663/250000)⟩, ⟨areaIndex (2,4,5),true,(81311/250000)⟩, ⟨areaIndex (2,3,8),true,(159541/500000)⟩,
   ⟨areaIndex (2,3,8),false,(349293/500000)⟩, ⟨areaIndex (0,4,5),true,(73663/250000)⟩, ⟨areaIndex (0,5,7),false,(335543/500000)⟩,
   ⟨areaIndex (0,3,4),true,(79699/250000)⟩, ⟨areaIndex (2,4,8),true,(34811/250000)⟩, ⟨areaIndex (0,4,7),true,(33199/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[219, 14, 23, 252, 3, 199],⟨areaIndex (2,5,7),false,(652717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[220, 13, 14, 19, 256, 4],⟨areaIndex (0,2,8),true,(66971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[10, 225, 24, 15, 11, 237, 236],⟨areaIndex (3,4,8),true,(124291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 237, 242, 3, 6, 256, 10],⟨areaIndex (0,5,7),true,(349693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[6, 238, 243, 4, 2, 22, 253],⟨areaIndex (0,7,8),true,(64639/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[204, 17, 241, 10, 260, 224],⟨areaIndex (0,3,8),false,(648627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[205, 18, 242, 11, 9, 259],⟨areaIndex (0,5,8),true,(108653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[13, 237, 32, 7, 11, 242, 233],⟨areaIndex (4,5,7),true,(123917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 231, 33, 244, 249, 22],⟨areaIndex (3,5,8),true,(115417/1000000)⟩⟩, .regular ⟨.polynomial 18,[261, 4, 239],⟨areaIndex (0,3,8),true,(157639/500000)⟩⟩,
   .regular ⟨.polynomial 28,[209, 246, 1],⟨areaIndex (2,3,8),false,(698583/1000000)⟩⟩, .regular ⟨.polynomial 29,[266, 4, 14, 1, 230],⟨areaIndex (0,2,8),true,(133943/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(133943/1000000)⟩, ⟨areaIndex (2,3,8),false,(698583/1000000)⟩, ⟨areaIndex (0,3,8),true,(157639/500000)⟩,
   ⟨areaIndex (3,5,8),true,(115417/1000000)⟩, ⟨areaIndex (4,5,7),true,(123917/1000000)⟩, ⟨areaIndex (0,5,8),true,(108653/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(648627/1000000)⟩, ⟨areaIndex (0,7,8),true,(64639/500000)⟩, ⟨areaIndex (0,5,7),true,(349693/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(124291/1000000)⟩, ⟨areaIndex (0,2,8),true,(66971/500000)⟩, ⟨areaIndex (2,5,7),false,(652717/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 3,[265, 242, 264, 3, 6],⟨areaIndex (3,5,7),true,(58027/500000)⟩⟩, .regular ⟨.polynomial 22,[16, 4, 266, 249, 212],⟨areaIndex (0,5,8),true,(54327/500000)⟩⟩,
   .regular ⟨.polynomial 6,[271, 31, 267, 15, 270, 14, 231],⟨areaIndex (0,2,7),true,(1923/15625)⟩⟩, .regular ⟨.polynomial 7,[270, 7, 268, 254, 18, 249, 214],⟨areaIndex (0,4,7),true,(132797/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[271, 242, 257, 265, 19, 13, 235],⟨areaIndex (2,4,8),true,(69623/500000)⟩⟩, .regular ⟨.polynomial 30,[272, 239, 7, 79, 5, 246, 6],⟨areaIndex (0,7,9),true,(6297/62500)⟩⟩,
   .regular ⟨.polynomial 23,[267, 4, 244],⟨areaIndex (0,4,5),true,(147327/500000)⟩⟩, .regular ⟨.polynomial 31,[3, 1, 244],⟨areaIndex (0,4,9),true,(326549/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[3, 256, 246],⟨areaIndex (2,4,5),true,(162623/500000)⟩⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (0,2,5),true,(147327/500000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (2,3,4),false,(337377/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[242, 10, 19, 275, 278, 264],⟨areaIndex (2,3,7),true,(103661/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(103661/1000000)⟩, ⟨areaIndex (2,3,4),false,(337377/500000)⟩, ⟨areaIndex (0,2,5),true,(147327/500000)⟩,
   ⟨areaIndex (2,4,5),true,(162623/500000)⟩, ⟨areaIndex (0,4,9),true,(326549/1000000)⟩, ⟨areaIndex (0,4,5),true,(147327/500000)⟩,
   ⟨areaIndex (0,7,9),true,(6297/62500)⟩, ⟨areaIndex (2,4,8),true,(69623/500000)⟩, ⟨areaIndex (0,4,7),true,(132797/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(1923/15625)⟩, ⟨areaIndex (0,5,8),true,(54327/500000)⟩, ⟨areaIndex (3,5,7),true,(58027/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[243, 11, 20, 276, 2, 223],⟨areaIndex (2,5,7),false,(652713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[244, 16, 11, 15, 280, 3],⟨areaIndex (0,2,8),true,(16743/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[244, 252, 12, 275, 11, 265, 43],⟨areaIndex (2,7,8),true,(4897/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 261, 266, 3, 5, 280, 8],⟨areaIndex (0,5,7),true,(69939/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[5, 262, 267, 4, 2, 18, 277],⟨areaIndex (0,7,8),true,(129279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 252, 2, 265, 270, 16],⟨areaIndex (3,5,8),true,(57709/500000)⟩⟩,
   .regular ⟨.polynomial 18,[282, 1, 260],⟨areaIndex (0,3,8),true,(315279/1000000)⟩⟩, .regular ⟨.polynomial 22,[9, 1, 284, 267, 230],⟨areaIndex (0,5,8),true,(21731/200000)⟩⟩,
   .regular ⟨.polynomial 23,[281, 0, 258],⟨areaIndex (0,4,5),true,(58931/200000)⟩⟩, .regular ⟨.polynomial 15,[0],⟨areaIndex (0,2,5),true,(58931/200000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 82, 288, 13, 255],⟨areaIndex (2,5,9),true,(33803/250000)⟩⟩, .regular ⟨.polynomial 33,[284, 0, 259, 1, 15, 271, 67],⟨areaIndex (0,8,9),true,(22409/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(22409/125000)⟩, ⟨areaIndex (2,5,9),true,(33803/250000)⟩, ⟨areaIndex (0,2,5),true,(58931/200000)⟩,
   ⟨areaIndex (0,4,5),true,(58931/200000)⟩, ⟨areaIndex (0,5,8),true,(21731/200000)⟩, ⟨areaIndex (0,3,8),true,(315279/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(57709/500000)⟩, ⟨areaIndex (0,7,8),true,(129279/1000000)⟩, ⟨areaIndex (0,5,7),true,(69939/200000)⟩,
   ⟨areaIndex (2,7,8),true,(4897/40000)⟩, ⟨areaIndex (0,2,8),true,(16743/125000)⟩, ⟨areaIndex (2,5,7),false,(652713/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(58931/200000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(315279/1000000)⟩, ⟨areaIndex (0,4,5),true,(58931/200000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(69939/200000)⟩, ⟨areaIndex (0,5,8),true,(21731/200000)⟩,
   ⟨areaIndex (0,7,8),true,(129279/1000000)⟩, ⟨areaIndex (0,7,9),true,(6297/62500)⟩, ⟨areaIndex (0,8,9),true,(22409/125000)⟩,
   ⟨areaIndex (1,2,7),true,(47263/500000)⟩, ⟨areaIndex (2,4,5),false,(139623/200000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(58027/500000)⟩, ⟨areaIndex (3,5,8),true,(57709/500000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state20.contains) = true := by decide +kernel
  intro e he
  exact hb21 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpmpStage0
