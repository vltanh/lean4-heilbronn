module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmpmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153/500)), ((21139/200000),(72207/125000)), ((25601/62500),(881577/1000000)), ((83193/200000),(907/1000)), ((85139/250000),(190331/250000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((447707/1000000),(907/1000)), ((345429/1000000),(49693/62500)), ((5169/40000),(26691/50000)), ((475329/1000000),(429573/500000)), ((71/100),(1)), ((119863/1000000),(146649/250000))]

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
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (1,3,7) true,
   Bracket.fact (0,3,8) true, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(12979111049/15625000000)⟩, ⟨areaIndex (2,4,9),false,(7886178997/12500000000)⟩, ⟨areaIndex (2,3,5),false,(60119107/62500000)⟩,
   ⟨areaIndex (2,3,4),false,(32651071/50000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(167517355347/250000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(85139/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(146058946797/1000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(9712091/25000000)⟩, ⟨areaIndex (0,2,3),true,(7535972401/31250000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(133846144043/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (12979111049/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (7886178997/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (60119107/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (32651071/50000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (167517355347/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (85139/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (146058946797/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (9712091/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (7535972401/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (133846144043/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 4 2 5 7 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 4 2 5 8 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 4 0 3 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (0,3,5,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,3,7,8)

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,5,7,8)

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (2,3,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,5,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (2,5,8,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,5,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def terms18 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,3,8) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,4,9) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (2,5,7) 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (2,5,9) 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (3,5,9) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (4,5,9) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,4,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,4,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,3,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 3 5 0 1 4 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (0,4,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨0,2,3,5,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 3 5 0 2 4 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,3,4,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   clause18_holds S hbox hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 33, 19],⟨areaIndex (0,3,8),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[44, 21, 39, 31, 7],⟨areaIndex (2,3,7),true,(98813/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[45, 20, 41, 31, 4],⟨areaIndex (0,3,9),true,(137043/1000000)⟩⟩, .regular ⟨.polynomial 3,[42, 20, 41, 22, 2],⟨areaIndex (3,5,7),true,(105441/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 16, 38, 31, 5],⟨areaIndex (0,4,7),true,(98393/1000000)⟩⟩, .regular ⟨.polynomial 5,[47, 16, 40, 31, 9],⟨areaIndex (2,4,8),true,(38157/250000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 14, 30, 24, 6],⟨areaIndex (3,5,8),true,(21787/200000)⟩⟩, .regular ⟨.polynomial 7,[32, 42, 17, 49, 31, 2, 12],⟨areaIndex (2,7,8),true,(106297/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[32, 42, 16, 50, 31, 43, 13],⟨areaIndex (2,8,9),true,(131363/1000000)⟩⟩, .regular ⟨.polynomial 9,[47, 3, 26, 51, 46, 36, 12],⟨areaIndex (0,7,8),true,(29199/250000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 48, 6],⟨areaIndex (0,5,7),false,(21303/31250)⟩⟩, .regular ⟨.polynomial 11,[17, 44, 4],⟨areaIndex (0,3,8),false,(339101/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(339101/500000)⟩, ⟨areaIndex (0,5,7),false,(21303/31250)⟩, ⟨areaIndex (0,7,8),true,(29199/250000)⟩,
   ⟨areaIndex (2,8,9),true,(131363/1000000)⟩, ⟨areaIndex (2,7,8),true,(106297/1000000)⟩, ⟨areaIndex (3,5,8),true,(21787/200000)⟩,
   ⟨areaIndex (2,4,8),true,(38157/250000)⟩, ⟨areaIndex (0,4,7),true,(98393/1000000)⟩, ⟨areaIndex (3,5,7),true,(105441/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(137043/1000000)⟩, ⟨areaIndex (2,3,7),true,(98813/1000000)⟩, ⟨areaIndex (0,3,8),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[50, 2, 29],⟨areaIndex (0,3,8),true,(75699/250000)⟩⟩, .regular ⟨.polynomial 13,[46, 3, 23],⟨areaIndex (0,5,7),true,(75699/250000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 41, 35],⟨areaIndex (2,3,4),true,(284813/1000000)⟩⟩, .regular ⟨.polynomial 15,[39, 7, 25],⟨areaIndex (2,5,7),true,(292297/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[40, 7, 24],⟨areaIndex (2,5,9),true,(317363/1000000)⟩⟩, .regular ⟨.polynomial 17,[13, 33, 26],⟨areaIndex (3,5,9),true,(291441/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[31],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩, .regular ⟨.polynomial 18,[2],⟨areaIndex (4,5,9),false,(682637/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[56],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 20,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[28, 18, 8, 60, 65, 52],⟨areaIndex (2,3,7),true,(102221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[29, 19, 9, 61, 63, 52, 6],⟨areaIndex (2,7,9),true,(116707/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(116707/1000000)⟩, ⟨areaIndex (2,3,7),true,(102221/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (4,5,9),false,(682637/1000000)⟩, ⟨areaIndex (2,5,9),false,(721/1000)⟩,
   ⟨areaIndex (3,5,9),true,(291441/1000000)⟩, ⟨areaIndex (2,5,9),true,(317363/1000000)⟩, ⟨areaIndex (2,5,7),true,(292297/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(284813/1000000)⟩, ⟨areaIndex (0,5,7),true,(75699/250000)⟩, ⟨areaIndex (0,3,8),true,(75699/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[30, 17, 57, 11, 67, 3],⟨areaIndex (0,2,8),true,(60733/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[31, 18, 58, 12, 65, 54, 8],⟨areaIndex (2,8,9),true,(42547/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[14, 43, 16, 64, 65, 19],⟨areaIndex (3,5,7),true,(13763/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[32, 41, 60, 62, 70, 12, 57],⟨areaIndex (2,3,8),true,(155031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[33, 42, 61, 63, 69, 55, 12],⟨areaIndex (2,7,8),true,(16003/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[18, 39, 19, 62, 68, 2],⟨areaIndex (3,5,8),true,(109699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[33, 51, 57, 7, 9, 69, 66],⟨areaIndex (0,5,7),true,(169051/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[34, 52, 58, 8, 6, 18, 66],⟨areaIndex (0,7,8),true,(31733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[10, 2, 56, 4, 79, 78, 76],⟨areaIndex (0,1,8),true,(98963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[11, 3, 57, 5, 11],⟨areaIndex (2,3,8),false,(704301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 51, 5, 11, 62, 56, 48],⟨areaIndex (4,5,7),true,(15711/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,3, true⟩,[16, 43, 9, 59, 78, 41, 32],⟨areaIndex (0,3,8),false,(302151/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(302151/500000)⟩, ⟨areaIndex (4,5,7),true,(15711/125000)⟩, ⟨areaIndex (2,3,8),false,(704301/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(98963/1000000)⟩, ⟨areaIndex (0,7,8),true,(31733/250000)⟩, ⟨areaIndex (0,5,7),true,(169051/500000)⟩,
   ⟨areaIndex (3,5,8),true,(109699/1000000)⟩, ⟨areaIndex (2,7,8),true,(16003/125000)⟩, ⟨areaIndex (2,3,8),true,(155031/500000)⟩,
   ⟨areaIndex (3,5,7),true,(13763/125000)⟩, ⟨areaIndex (2,8,9),true,(42547/250000)⟩, ⟨areaIndex (0,2,8),true,(60733/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[17, 44, 10, 60, 14, 65],⟨areaIndex (2,3,8),false,(661021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 45, 11, 61, 67, 19],⟨areaIndex (3,5,8),true,(127109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[18, 47, 50, 3, 80, 17, 78],⟨areaIndex (0,2,7),true,(31719/200000)⟩⟩, .regular ⟨.polynomial 21,[77, 7, 56],⟨areaIndex (0,3,8),true,(78233/250000)⟩⟩,
   .regular ⟨.polynomial 22,[67, 16, 52],⟨areaIndex (2,4,9),true,(302707/1000000)⟩⟩, .regular ⟨.polynomial 23,[65, 12, 51],⟨areaIndex (2,5,7),true,(39253/125000)⟩⟩,
   .regular ⟨.polynomial 24,[66, 16, 50],⟨areaIndex (2,5,9),true,(89047/250000)⟩⟩, .regular ⟨.polynomial 25,[16, 59, 52],⟨areaIndex (3,5,9),true,(37013/125000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 56, 53],⟨areaIndex (4,5,9),true,(38961/125000)⟩⟩, .regular ⟨.polynomial 2,[88, 1, 84, 74, 23],⟨areaIndex (0,3,9),true,(149887/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[85, 63, 84, 8, 10],⟨areaIndex (3,5,7),true,(25273/200000)⟩⟩, .regular ⟨.polynomial 5,[89, 58, 82, 6, 51],⟨areaIndex (2,4,8),true,(155133/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(155133/1000000)⟩, ⟨areaIndex (3,5,7),true,(25273/200000)⟩, ⟨areaIndex (0,3,9),true,(149887/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(38961/125000)⟩, ⟨areaIndex (3,5,9),true,(37013/125000)⟩, ⟨areaIndex (2,5,9),true,(89047/250000)⟩,
   ⟨areaIndex (2,5,7),true,(39253/125000)⟩, ⟨areaIndex (2,4,9),true,(302707/1000000)⟩, ⟨areaIndex (0,3,8),true,(78233/250000)⟩,
   ⟨areaIndex (0,2,7),true,(31719/200000)⟩, ⟨areaIndex (3,5,8),true,(127109/1000000)⟩, ⟨areaIndex (2,3,8),false,(661021/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[27, 10, 87, 72, 26],⟨areaIndex (0,5,8),true,(110259/1000000)⟩⟩, .regular ⟨.polynomial 6,[79, 57, 73, 5, 30],⟨areaIndex (3,5,8),true,(127711/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[85, 1, 64],⟨areaIndex (0,4,5),true,(296259/1000000)⟩⟩, .regular ⟨.polynomial 29,[3, 75, 65],⟨areaIndex (2,4,5),true,(341133/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 68, 61],⟨areaIndex (3,5,9),true,(62473/200000)⟩⟩, .regular ⟨.polynomial 18,[8],⟨areaIndex (2,5,9),false,(86039/125000)⟩⟩,
   .regular ⟨.polynomial 18,[11],⟨areaIndex (4,5,9),false,(160953/250000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (0,2,5),true,(296259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[62, 9, 25, 94, 99, 86],⟨areaIndex (2,3,7),true,(53977/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[63, 10, 26, 95, 97, 86, 14],⟨areaIndex (2,7,9),true,(120809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[64, 8, 9, 18, 101, 2],⟨areaIndex (0,2,8),true,(16943/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[65, 9, 10, 19, 99, 88, 16],⟨areaIndex (2,8,9),true,(11661/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(11661/62500)⟩, ⟨areaIndex (0,2,8),true,(16943/125000)⟩, ⟨areaIndex (2,7,9),true,(120809/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(53977/500000)⟩, ⟨areaIndex (0,2,5),true,(296259/1000000)⟩, ⟨areaIndex (4,5,9),false,(160953/250000)⟩,
   ⟨areaIndex (2,5,9),false,(86039/125000)⟩, ⟨areaIndex (3,5,9),true,(62473/200000)⟩, ⟨areaIndex (2,4,5),true,(341133/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(296259/1000000)⟩, ⟨areaIndex (3,5,8),true,(127711/1000000)⟩, ⟨areaIndex (0,5,8),true,(110259/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[24, 77, 28, 98, 99, 10],⟨areaIndex (3,5,7),true,(63229/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[66, 75, 12, 96, 22, 88, 19],⟨areaIndex (2,7,8),true,(6639/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[65, 83, 89, 5, 6, 101, 11],⟨areaIndex (0,5,7),true,(352903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[66, 84, 90, 6, 4, 23, 98],⟨areaIndex (0,7,8),true,(6519/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[27, 81, 2, 7, 12, 86, 78],⟨areaIndex (4,5,7),true,(12791/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,3, true⟩,[11, 73, 5, 89, 108, 71, 19],⟨areaIndex (0,3,8),false,(589467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[12, 74, 6, 90, 44, 95],⟨areaIndex (2,3,8),false,(32467/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[13, 75, 7, 91, 97, 14],⟨areaIndex (3,5,8),true,(135973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[13, 77, 80, 3, 110, 12, 108],⟨areaIndex (0,2,7),true,(41261/250000)⟩⟩, .regular ⟨.polynomial 21,[107, 5, 86],⟨areaIndex (0,3,8),true,(15819/50000)⟩⟩,
   .regular ⟨.polynomial 22,[97, 12, 82],⟨areaIndex (2,4,9),true,(306809/1000000)⟩⟩, .regular ⟨.polynomial 23,[95, 9, 81],⟨areaIndex (2,5,7),true,(15939/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(15939/50000)⟩, ⟨areaIndex (2,4,9),true,(306809/1000000)⟩, ⟨areaIndex (0,3,8),true,(15819/50000)⟩,
   ⟨areaIndex (0,2,7),true,(41261/250000)⟩, ⟨areaIndex (3,5,8),true,(135973/1000000)⟩, ⟨areaIndex (2,3,8),false,(32467/50000)⟩,
   ⟨areaIndex (0,3,8),false,(589467/1000000)⟩, ⟨areaIndex (4,5,7),true,(12791/100000)⟩, ⟨areaIndex (0,7,8),true,(6519/50000)⟩,
   ⟨areaIndex (0,5,7),true,(352903/1000000)⟩, ⟨areaIndex (2,7,8),true,(6639/50000)⟩, ⟨areaIndex (3,5,7),true,(63229/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 24,[96, 12, 80],⟨areaIndex (2,5,9),true,(11643/31250)⟩⟩, .regular ⟨.polynomial 25,[12, 89, 82],⟨areaIndex (3,5,9),true,(156229/500000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 86, 83],⟨areaIndex (4,5,9),true,(31391/100000)⟩⟩, .regular ⟨.polynomial 2,[118, 1, 114, 104, 53],⟨areaIndex (0,3,9),true,(30847/200000)⟩⟩,
   .regular ⟨.polynomial 3,[115, 93, 114, 8, 10],⟨areaIndex (3,5,7),true,(2046/15625)⟩⟩, .regular ⟨.polynomial 5,[119, 88, 112, 6, 81],⟨areaIndex (2,4,8),true,(77783/500000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 10, 117, 102, 56],⟨areaIndex (0,5,8),true,(115573/1000000)⟩⟩, .regular ⟨.polynomial 6,[109, 87, 103, 5, 25],⟨areaIndex (3,5,8),true,(27197/200000)⟩⟩,
   .regular ⟨.polynomial 28,[115, 1, 94],⟨areaIndex (0,4,5),true,(301573/1000000)⟩⟩, .regular ⟨.polynomial 29,[3, 105, 95],⟨areaIndex (2,4,5),true,(170783/500000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 98, 91],⟨areaIndex (3,5,9),true,(19809/62500)⟩⟩, .regular ⟨.polynomial 18,[8],⟨areaIndex (2,5,9),false,(68609/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(68609/100000)⟩, ⟨areaIndex (3,5,9),true,(19809/62500)⟩, ⟨areaIndex (2,4,5),true,(170783/500000)⟩,
   ⟨areaIndex (0,4,5),true,(301573/1000000)⟩, ⟨areaIndex (3,5,8),true,(27197/200000)⟩, ⟨areaIndex (0,5,8),true,(115573/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(77783/500000)⟩, ⟨areaIndex (3,5,7),true,(2046/15625)⟩, ⟨areaIndex (0,3,9),true,(30847/200000)⟩,
   ⟨areaIndex (4,5,9),true,(31391/100000)⟩, ⟨areaIndex (3,5,9),true,(156229/500000)⟩, ⟨areaIndex (2,5,9),true,(11643/31250)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 18,[11],⟨areaIndex (4,5,9),false,(19607/31250)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (0,2,5),true,(301573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[92, 9, 23, 124, 129, 116],⟨areaIndex (2,3,7),true,(109209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[93, 10, 24, 125, 127, 116, 14],⟨areaIndex (2,7,9),true,(122541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[94, 8, 9, 18, 131, 2],⟨areaIndex (0,2,8),true,(140071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[95, 9, 10, 19, 129, 118, 16],⟨areaIndex (2,8,9),true,(96749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[24, 107, 26, 128, 129, 10],⟨areaIndex (3,5,7),true,(65473/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[96, 105, 12, 126, 22, 118, 19],⟨areaIndex (2,7,8),true,(26867/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[95, 113, 119, 5, 6, 131, 11],⟨areaIndex (0,5,7),true,(17873/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[96, 114, 120, 6, 4, 23, 128],⟨areaIndex (0,7,8),true,(32879/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[27, 111, 2, 7, 12, 116, 108],⟨areaIndex (4,5,7),true,(643/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,3, true⟩,[11, 103, 5, 119, 138, 101, 19],⟨areaIndex (0,3,8),false,(18373/31250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(18373/31250)⟩, ⟨areaIndex (4,5,7),true,(643/5000)⟩, ⟨areaIndex (0,7,8),true,(32879/250000)⟩,
   ⟨areaIndex (0,5,7),true,(17873/50000)⟩, ⟨areaIndex (2,7,8),true,(26867/200000)⟩, ⟨areaIndex (3,5,7),true,(65473/500000)⟩,
   ⟨areaIndex (2,8,9),true,(96749/500000)⟩, ⟨areaIndex (0,2,8),true,(140071/1000000)⟩, ⟨areaIndex (2,7,9),true,(122541/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(109209/1000000)⟩, ⟨areaIndex (0,2,5),true,(301573/1000000)⟩, ⟨areaIndex (4,5,9),false,(19607/31250)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[12, 104, 6, 120, 74, 125],⟨areaIndex (2,3,8),false,(129701/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[13, 105, 7, 121, 127, 14],⟨areaIndex (3,5,8),true,(68517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[13, 107, 110, 3, 140, 12, 138],⟨areaIndex (0,2,7),true,(167713/1000000)⟩⟩, .regular ⟨.polynomial 21,[137, 5, 116],⟨areaIndex (0,3,8),true,(79379/250000)⟩⟩,
   .regular ⟨.polynomial 22,[127, 12, 112],⟨areaIndex (2,4,9),true,(308541/1000000)⟩⟩, .regular ⟨.polynomial 23,[125, 9, 111],⟨areaIndex (2,5,7),true,(64067/200000)⟩⟩,
   .regular ⟨.polynomial 24,[126, 12, 110],⟨areaIndex (2,5,9),true,(189749/500000)⟩⟩, .regular ⟨.polynomial 25,[12, 119, 112],⟨areaIndex (3,5,9),true,(158473/500000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 116, 113],⟨areaIndex (4,5,9),true,(1573/5000)⟩⟩, .regular ⟨.polynomial 2,[148, 1, 144, 134, 83],⟨areaIndex (0,3,9),true,(38857/250000)⟩⟩,
   .regular ⟨.polynomial 3,[145, 123, 144, 8, 10],⟨areaIndex (3,5,7),true,(131453/1000000)⟩⟩, .regular ⟨.polynomial 5,[149, 118, 142, 6, 111],⟨areaIndex (2,4,8),true,(155749/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(155749/1000000)⟩, ⟨areaIndex (3,5,7),true,(131453/1000000)⟩, ⟨areaIndex (0,3,9),true,(38857/250000)⟩,
   ⟨areaIndex (4,5,9),true,(1573/5000)⟩, ⟨areaIndex (3,5,9),true,(158473/500000)⟩, ⟨areaIndex (2,5,9),true,(189749/500000)⟩,
   ⟨areaIndex (2,5,7),true,(64067/200000)⟩, ⟨areaIndex (2,4,9),true,(308541/1000000)⟩, ⟨areaIndex (0,3,8),true,(79379/250000)⟩,
   ⟨areaIndex (0,2,7),true,(167713/1000000)⟩, ⟨areaIndex (3,5,8),true,(68517/500000)⟩, ⟨areaIndex (2,3,8),false,(129701/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 27,[22, 10, 147, 132, 86],⟨areaIndex (0,5,8),true,(58361/500000)⟩⟩, .regular ⟨.polynomial 28,[144, 0, 123],⟨areaIndex (0,4,5),true,(151361/500000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 134, 124],⟨areaIndex (2,4,5),true,(341749/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 127, 120],⟨areaIndex (3,5,9),true,(317453/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7],⟨areaIndex (2,5,9),false,(3427/5000)⟩⟩, .regular ⟨.polynomial 18,[10],⟨areaIndex (4,5,9),false,(310251/500000)⟩⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (0,2,5),true,(151361/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[121, 8, 22, 153, 158, 145],⟨areaIndex (2,3,7),true,(27337/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[122, 9, 23, 154, 156, 145, 13],⟨areaIndex (2,7,9),true,(15409/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[123, 19, 8, 17, 160, 2],⟨areaIndex (0,2,8),true,(14119/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[124, 20, 9, 18, 158, 147, 15],⟨areaIndex (2,8,9),true,(49089/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[124, 133, 10, 154, 20, 146, 17],⟨areaIndex (2,7,8),true,(134921/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(134921/1000000)⟩, ⟨areaIndex (2,8,9),true,(49089/250000)⟩, ⟨areaIndex (0,2,8),true,(14119/100000)⟩,
   ⟨areaIndex (2,7,9),true,(15409/125000)⟩, ⟨areaIndex (2,3,7),true,(27337/250000)⟩, ⟨areaIndex (0,2,5),true,(151361/500000)⟩,
   ⟨areaIndex (4,5,9),false,(310251/500000)⟩, ⟨areaIndex (2,5,9),false,(3427/5000)⟩, ⟨areaIndex (3,5,9),true,(317453/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(341749/1000000)⟩, ⟨areaIndex (0,4,5),true,(151361/500000)⟩, ⟨areaIndex (0,5,8),true,(58361/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[123, 141, 147, 4, 5, 159, 10],⟨areaIndex (0,5,7),true,(71689/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[124, 142, 148, 5, 3, 21, 156],⟨areaIndex (0,7,8),true,(131837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[25, 139, 2, 6, 11, 144, 136],⟨areaIndex (4,5,7),true,(4021/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,3, true⟩,[10, 131, 4, 147, 166, 129, 17],⟨areaIndex (0,3,8),false,(14687/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[11, 132, 5, 148, 102, 153],⟨areaIndex (2,3,8),false,(129649/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[12, 133, 6, 149, 155, 13],⟨areaIndex (3,5,8),true,(137241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[12, 135, 138, 3, 168, 11, 166],⟨areaIndex (0,2,7),true,(168719/1000000)⟩⟩, .regular ⟨.polynomial 21,[165, 5, 144],⟨areaIndex (0,3,8),true,(317837/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[155, 11, 140],⟨areaIndex (2,4,9),true,(38659/125000)⟩⟩, .regular ⟨.polynomial 23,[153, 9, 139],⟨areaIndex (2,5,7),true,(320921/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[154, 11, 138],⟨areaIndex (2,5,9),true,(95589/250000)⟩⟩, .regular ⟨.polynomial 26,[8, 143, 140],⟨areaIndex (4,5,9),true,(19667/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(19667/62500)⟩, ⟨areaIndex (2,5,9),true,(95589/250000)⟩, ⟨areaIndex (2,5,7),true,(320921/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(38659/125000)⟩, ⟨areaIndex (0,3,8),true,(317837/1000000)⟩, ⟨areaIndex (0,2,7),true,(168719/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(137241/1000000)⟩, ⟨areaIndex (2,3,8),false,(129649/200000)⟩, ⟨areaIndex (0,3,8),false,(14687/25000)⟩,
   ⟨areaIndex (4,5,7),true,(4021/31250)⟩, ⟨areaIndex (0,7,8),true,(131837/1000000)⟩, ⟨areaIndex (0,5,7),true,(71689/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 2,[175, 20, 171, 161, 110],⟨areaIndex (0,3,9),true,(155563/1000000)⟩⟩, .regular ⟨.polynomial 3,[172, 150, 171, 7, 9],⟨areaIndex (3,5,7),true,(32897/250000)⟩⟩,
   .regular ⟨.polynomial 5,[176, 145, 169, 5, 138],⟨areaIndex (2,4,8),true,(155827/1000000)⟩⟩, .regular ⟨.polynomial 27,[20, 9, 174, 159, 113],⟨areaIndex (0,5,8),true,(23393/200000)⟩⟩,
   .regular ⟨.polynomial 28,[171, 0, 150],⟨areaIndex (0,4,5),true,(60593/200000)⟩⟩, .regular ⟨.polynomial 29,[2, 161, 151],⟨areaIndex (2,4,5),true,(341827/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 154, 147],⟨areaIndex (3,5,9),true,(79397/250000)⟩⟩, .regular ⟨.polynomial 18,[7],⟨areaIndex (2,5,9),false,(42833/62500)⟩⟩,
   .regular ⟨.polynomial 18,[9],⟨areaIndex (4,5,9),false,(154411/250000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (0,2,5),true,(60593/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[148, 8, 21, 180, 185, 172],⟨areaIndex (2,3,7),true,(21877/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[149, 9, 22, 181, 183, 172, 12],⟨areaIndex (2,7,9),true,(61787/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(61787/500000)⟩, ⟨areaIndex (2,3,7),true,(21877/200000)⟩, ⟨areaIndex (0,2,5),true,(60593/200000)⟩,
   ⟨areaIndex (4,5,9),false,(154411/250000)⟩, ⟨areaIndex (2,5,9),false,(42833/62500)⟩, ⟨areaIndex (3,5,9),true,(79397/250000)⟩,
   ⟨areaIndex (2,4,5),true,(341827/1000000)⟩, ⟨areaIndex (0,4,5),true,(60593/200000)⟩, ⟨areaIndex (0,5,8),true,(23393/200000)⟩,
   ⟨areaIndex (2,4,8),true,(155827/1000000)⟩, ⟨areaIndex (3,5,7),true,(32897/250000)⟩, ⟨areaIndex (0,3,9),true,(155563/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[150, 18, 8, 16, 187, 2],⟨areaIndex (0,2,8),true,(70727/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[151, 19, 9, 17, 185, 174, 14],⟨areaIndex (2,8,9),true,(49373/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[151, 160, 10, 181, 19, 173, 16],⟨areaIndex (2,7,8),true,(67571/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[150, 168, 174, 4, 5, 186, 10],⟨areaIndex (0,5,7),true,(179327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[151, 169, 175, 5, 3, 20, 183],⟨areaIndex (0,7,8),true,(1649/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[24, 166, 2, 6, 11, 171, 163],⟨areaIndex (4,5,7),true,(128697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,3, true⟩,[10, 158, 4, 174, 193, 156, 17],⟨areaIndex (0,3,8),false,(587431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[11, 159, 5, 175, 129, 180],⟨areaIndex (2,3,8),false,(324109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[12, 160, 6, 176, 182, 13],⟨areaIndex (3,5,8),true,(137273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[12, 162, 165, 3, 195, 11, 193],⟨areaIndex (0,2,7),true,(84553/500000)⟩⟩,
   .regular ⟨.polynomial 21,[192, 5, 171],⟨areaIndex (0,3,8),true,(1987/6250)⟩⟩, .regular ⟨.polynomial 22,[182, 11, 167],⟨areaIndex (2,4,9),true,(154787/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(154787/500000)⟩, ⟨areaIndex (0,3,8),true,(1987/6250)⟩, ⟨areaIndex (0,2,7),true,(84553/500000)⟩,
   ⟨areaIndex (3,5,8),true,(137273/1000000)⟩, ⟨areaIndex (2,3,8),false,(324109/500000)⟩, ⟨areaIndex (0,3,8),false,(587431/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(128697/1000000)⟩, ⟨areaIndex (0,7,8),true,(1649/12500)⟩, ⟨areaIndex (0,5,7),true,(179327/500000)⟩,
   ⟨areaIndex (2,7,8),true,(67571/500000)⟩, ⟨areaIndex (2,8,9),true,(49373/250000)⟩, ⟨areaIndex (0,2,8),true,(70727/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 23,[180, 9, 166],⟨areaIndex (2,5,7),true,(160571/500000)⟩⟩, .regular ⟨.polynomial 24,[181, 11, 165],⟨areaIndex (2,5,9),true,(95873/250000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 170, 167],⟨areaIndex (4,5,9),true,(314697/1000000)⟩⟩, .regular ⟨.polynomial 2,[202, 20, 198, 188, 137],⟨areaIndex (0,3,9),true,(155599/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[199, 177, 198, 7, 9],⟨areaIndex (3,5,7),true,(32901/250000)⟩⟩, .regular ⟨.polynomial 5,[203, 172, 196, 5, 165],⟨areaIndex (2,4,8),true,(155859/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[20, 9, 201, 186, 140],⟨areaIndex (0,5,8),true,(117013/1000000)⟩⟩, .regular ⟨.polynomial 28,[198, 0, 177],⟨areaIndex (0,4,5),true,(303013/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 188, 178],⟨areaIndex (2,4,5),true,(341859/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 181, 174],⟨areaIndex (3,5,9),true,(79401/250000)⟩⟩,
   .regular ⟨.polynomial 18,[7],⟨areaIndex (2,5,9),false,(685303/1000000)⟩⟩, .regular ⟨.polynomial 18,[9],⟨areaIndex (4,5,9),false,(154127/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(154127/250000)⟩, ⟨areaIndex (2,5,9),false,(685303/1000000)⟩, ⟨areaIndex (3,5,9),true,(79401/250000)⟩,
   ⟨areaIndex (2,4,5),true,(341859/1000000)⟩, ⟨areaIndex (0,4,5),true,(303013/1000000)⟩, ⟨areaIndex (0,5,8),true,(117013/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(155859/1000000)⟩, ⟨areaIndex (3,5,7),true,(32901/250000)⟩, ⟨areaIndex (0,3,9),true,(155599/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(314697/1000000)⟩, ⟨areaIndex (2,5,9),true,(95873/250000)⟩, ⟨areaIndex (2,5,7),true,(160571/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 19,[4],⟨areaIndex (0,2,5),true,(303013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[175, 8, 21, 207, 212, 199],⟨areaIndex (2,3,7),true,(10939/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[176, 9, 22, 208, 210, 199, 12],⟨areaIndex (2,7,9),true,(61847/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[177, 18, 8, 16, 214, 2],⟨areaIndex (0,2,8),true,(70757/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[178, 19, 9, 17, 212, 201, 14],⟨areaIndex (2,8,9),true,(19793/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[178, 187, 10, 208, 19, 200, 16],⟨areaIndex (2,7,8),true,(135227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[177, 195, 201, 4, 5, 213, 10],⟨areaIndex (0,5,7),true,(71739/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[178, 196, 202, 5, 3, 20, 210],⟨areaIndex (0,7,8),true,(131941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[24, 193, 2, 6, 11, 198, 190],⟨areaIndex (4,5,7),true,(128703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,3, true⟩,[10, 185, 4, 201, 220, 183, 17],⟨areaIndex (0,3,8),false,(73427/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[11, 186, 5, 202, 156, 207],⟨areaIndex (2,3,8),false,(40513/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[12, 187, 6, 203, 209, 13],⟨areaIndex (3,5,8),true,(137281/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(137281/1000000)⟩, ⟨areaIndex (2,3,8),false,(40513/62500)⟩, ⟨areaIndex (0,3,8),false,(73427/125000)⟩,
   ⟨areaIndex (4,5,7),true,(128703/1000000)⟩, ⟨areaIndex (0,7,8),true,(131941/1000000)⟩, ⟨areaIndex (0,5,7),true,(71739/200000)⟩,
   ⟨areaIndex (2,7,8),true,(135227/1000000)⟩, ⟨areaIndex (2,8,9),true,(19793/100000)⟩, ⟨areaIndex (0,2,8),true,(70757/500000)⟩,
   ⟨areaIndex (2,7,9),true,(61847/500000)⟩, ⟨areaIndex (2,3,7),true,(10939/100000)⟩, ⟨areaIndex (0,2,5),true,(303013/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[12, 189, 192, 3, 222, 11, 220],⟨areaIndex (0,2,7),true,(169253/1000000)⟩⟩, .regular ⟨.polynomial 21,[219, 5, 198],⟨areaIndex (0,3,8),true,(317941/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 8, 199],⟨areaIndex (2,3,8),true,(337617/1000000)⟩⟩, .regular ⟨.polynomial 22,[210, 12, 195],⟨areaIndex (2,4,9),true,(154847/500000)⟩⟩,
   .regular ⟨.polynomial 23,[208, 10, 194],⟨areaIndex (2,5,7),true,(321227/1000000)⟩⟩, .regular ⟨.polynomial 24,[209, 12, 193],⟨areaIndex (2,5,9),true,(38393/100000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 198, 195],⟨areaIndex (4,5,9),true,(314703/1000000)⟩⟩, .regular ⟨.polynomial 2,[230, 21, 226, 216, 165],⟨areaIndex (0,3,9),true,(155603/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[227, 205, 226, 8, 10],⟨areaIndex (3,5,7),true,(16451/125000)⟩⟩, .regular ⟨.polynomial 5,[231, 200, 224, 5, 193],⟨areaIndex (2,4,8),true,(155871/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[21, 10, 229, 214, 168],⟨areaIndex (0,5,8),true,(117023/1000000)⟩⟩, .regular ⟨.polynomial 31,[236, 11, 226, 222, 158, 213, 197],⟨areaIndex (1,4,8),true,(20933/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(20933/200000)⟩, ⟨areaIndex (0,5,8),true,(117023/1000000)⟩, ⟨areaIndex (2,4,8),true,(155871/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(16451/125000)⟩, ⟨areaIndex (0,3,9),true,(155603/1000000)⟩, ⟨areaIndex (4,5,9),true,(314703/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(38393/100000)⟩, ⟨areaIndex (2,5,7),true,(321227/1000000)⟩, ⟨areaIndex (2,4,9),true,(154847/500000)⟩,
   ⟨areaIndex (2,3,8),true,(337617/1000000)⟩, ⟨areaIndex (0,3,8),true,(317941/1000000)⟩, ⟨areaIndex (0,2,7),true,(169253/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 28,[227, 1, 206],⟨areaIndex (0,4,5),true,(303023/1000000)⟩⟩, .regular ⟨.polynomial 29,[3, 217, 207],⟨areaIndex (2,4,5),true,(341871/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 210, 203],⟨areaIndex (3,5,9),true,(39701/125000)⟩⟩, .regular ⟨.polynomial 18,[8],⟨areaIndex (2,5,9),false,(685297/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[10],⟨areaIndex (4,5,9),false,(61607/100000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (0,2,5),true,(303023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[204, 9, 23, 236, 241, 228],⟨areaIndex (2,3,7),true,(109391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[205, 19, 8, 17, 242, 1],⟨areaIndex (0,2,8),true,(141527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[206, 20, 9, 18, 240, 229, 14],⟨areaIndex (2,8,9),true,(39619/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[206, 215, 10, 236, 20, 228, 16],⟨areaIndex (2,7,8),true,(135259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[205, 223, 229, 3, 4, 241, 9],⟨areaIndex (0,5,7),true,(358703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[206, 224, 230, 4, 3, 21, 238],⟨areaIndex (0,7,8),true,(26389/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(26389/200000)⟩, ⟨areaIndex (0,5,7),true,(358703/1000000)⟩, ⟨areaIndex (2,7,8),true,(135259/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(39619/200000)⟩, ⟨areaIndex (0,2,8),true,(141527/1000000)⟩, ⟨areaIndex (2,3,7),true,(109391/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(303023/1000000)⟩, ⟨areaIndex (4,5,9),false,(61607/100000)⟩, ⟨areaIndex (2,5,9),false,(685297/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(39701/125000)⟩, ⟨areaIndex (2,4,5),true,(341871/1000000)⟩, ⟨areaIndex (0,4,5),true,(303023/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[182, 24, 228, 21, 6, 243],⟨areaIndex (0,5,8),true,(3657/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[26, 222, 3, 6, 11, 227, 219],⟨areaIndex (4,5,7),true,(64353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,3, true⟩,[10, 214, 5, 230, 249, 212, 18],⟨areaIndex (0,3,8),false,(146853/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[11, 215, 6, 231, 237, 12],⟨areaIndex (3,5,8),true,(68641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[11, 217, 220, 2, 250, 10, 248],⟨areaIndex (0,2,7),true,(169309/1000000)⟩⟩, .regular ⟨.polynomial 21,[247, 5, 226],⟨areaIndex (0,3,8),true,(63589/200000)⟩⟩,
   .regular ⟨.polynomial 32,[245, 5, 224],⟨areaIndex (0,4,5),true,(18939/62500)⟩⟩, .regular ⟨.polynomial 30,[12, 9, 228],⟨areaIndex (2,3,8),true,(6753/20000)⟩⟩,
   .regular ⟨.polynomial 23,[236, 10, 222],⟨areaIndex (2,5,7),true,(321259/1000000)⟩⟩, .regular ⟨.polynomial 24,[237, 12, 221],⟨areaIndex (2,5,9),true,(76819/200000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 226, 223],⟨areaIndex (4,5,9),true,(157353/500000)⟩⟩, .regular ⟨.polynomial 33,[258, 10, 17, 5, 221],⟨areaIndex (0,2,8),true,(141529/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(141529/1000000)⟩, ⟨areaIndex (4,5,9),true,(157353/500000)⟩, ⟨areaIndex (2,5,9),true,(76819/200000)⟩,
   ⟨areaIndex (2,5,7),true,(321259/1000000)⟩, ⟨areaIndex (2,3,8),true,(6753/20000)⟩, ⟨areaIndex (0,4,5),true,(18939/62500)⟩,
   ⟨areaIndex (0,3,8),true,(63589/200000)⟩, ⟨areaIndex (0,2,7),true,(169309/1000000)⟩, ⟨areaIndex (3,5,8),true,(68641/500000)⟩,
   ⟨areaIndex (0,3,8),false,(146853/250000)⟩, ⟨areaIndex (4,5,7),true,(64353/500000)⟩, ⟨areaIndex (0,5,8),true,(3657/31250)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 2,[259, 21, 255, 245, 194],⟨areaIndex (0,3,9),true,(38901/250000)⟩⟩, .regular ⟨.polynomial 3,[256, 234, 255, 9, 10],⟨areaIndex (3,5,7),true,(131609/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 234, 227],⟨areaIndex (3,5,9),true,(317609/1000000)⟩⟩, .regular ⟨.polynomial 18,[4],⟨areaIndex (2,5,9),false,(342647/500000)⟩⟩,
   .regular ⟨.polynomial 18,[6],⟨areaIndex (4,5,9),false,(123181/200000)⟩⟩, .regular ⟨.polynomial 19,[10],⟨areaIndex (0,2,5),true,(18939/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[228, 4, 19, 260, 262, 251, 8],⟨areaIndex (2,7,9),true,(61879/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[229, 15, 18, 13, 263, 252, 9],⟨areaIndex (2,8,9),true,(49539/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[229, 238, 19, 259, 15, 251, 11],⟨areaIndex (2,7,8),true,(135271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[228, 246, 252, 26, 3, 264, 14],⟨areaIndex (0,5,7),true,(22419/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[229, 247, 253, 27, 10, 16, 261],⟨areaIndex (0,7,8),true,(65973/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[205, 19, 251, 15, 5, 266],⟨areaIndex (0,5,8),true,(4681/40000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(4681/40000)⟩, ⟨areaIndex (0,7,8),true,(65973/500000)⟩, ⟨areaIndex (0,5,7),true,(22419/62500)⟩,
   ⟨areaIndex (2,7,8),true,(135271/1000000)⟩, ⟨areaIndex (2,8,9),true,(49539/250000)⟩, ⟨areaIndex (2,7,9),true,(61879/500000)⟩,
   ⟨areaIndex (0,2,5),true,(18939/62500)⟩, ⟨areaIndex (4,5,9),false,(123181/200000)⟩, ⟨areaIndex (2,5,9),false,(342647/500000)⟩,
   ⟨areaIndex (3,5,9),true,(317609/1000000)⟩, ⟨areaIndex (3,5,7),true,(131609/1000000)⟩, ⟨areaIndex (0,3,9),true,(38901/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,0,3, true⟩,[8, 236, 4, 252, 271, 234, 11],⟨areaIndex (0,3,8),false,(587411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[9, 237, 5, 253, 207, 258],⟨areaIndex (2,3,8),false,(129641/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[10, 238, 6, 254, 260, 11],⟨areaIndex (3,5,8),true,(137283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[10, 240, 243, 25, 273, 9, 271],⟨areaIndex (0,2,7),true,(16933/100000)⟩⟩,
   .regular ⟨.polynomial 21,[270, 5, 249],⟨areaIndex (0,3,8),true,(158973/500000)⟩⟩, .regular ⟨.polynomial 21,[4, 271, 250],⟨areaIndex (0,7,8),false,(401411/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[269, 6, 248],⟨areaIndex (0,4,5),true,(12121/40000)⟩⟩, .regular ⟨.polynomial 22,[262, 12, 247],⟨areaIndex (2,4,9),true,(154879/500000)⟩⟩,
   .regular ⟨.polynomial 23,[260, 11, 246],⟨areaIndex (2,5,7),true,(321271/1000000)⟩⟩, .regular ⟨.polynomial 24,[261, 13, 245],⟨areaIndex (2,5,9),true,(96039/250000)⟩⟩,
   .regular ⟨.polynomial 33,[281, 10, 16, 5, 244],⟨areaIndex (0,2,8),true,(14153/100000)⟩⟩, .regular ⟨.polynomial 3,[278, 256, 277, 8, 10],⟨areaIndex (3,5,7),true,(13161/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(13161/100000)⟩, ⟨areaIndex (0,2,8),true,(14153/100000)⟩, ⟨areaIndex (2,5,9),true,(96039/250000)⟩,
   ⟨areaIndex (2,5,7),true,(321271/1000000)⟩, ⟨areaIndex (2,4,9),true,(154879/500000)⟩, ⟨areaIndex (0,4,5),true,(12121/40000)⟩,
   ⟨areaIndex (0,7,8),false,(401411/1000000)⟩, ⟨areaIndex (0,3,8),true,(158973/500000)⟩, ⟨areaIndex (0,2,7),true,(16933/100000)⟩,
   ⟨areaIndex (3,5,8),true,(137283/1000000)⟩, ⟨areaIndex (2,3,8),false,(129641/200000)⟩, ⟨areaIndex (0,3,8),false,(587411/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 5,[282, 251, 275, 4, 244],⟨areaIndex (2,4,8),true,(77939/500000)⟩⟩, .regular ⟨.polynomial 34,[283, 1, 268, 280, 9, 263, 219],⟨areaIndex (0,4,7),true,(144893/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[280, 0, 263],⟨areaIndex (0,3,4),true,(330893/1000000)⟩⟩, .regular ⟨.polynomial 10,[249, 281, 3],⟨areaIndex (0,5,7),false,(655527/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 268, 258],⟨areaIndex (2,4,5),true,(170939/500000)⟩⟩, .regular ⟨.polynomial 18,[7],⟨areaIndex (4,5,9),false,(153961/250000)⟩⟩,
   .regular ⟨.polynomial 19,[11],⟨areaIndex (0,2,5),true,(12121/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[253, 7, 21, 285, 287, 276, 9],⟨areaIndex (2,7,9),true,(24753/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[254, 17, 20, 15, 288, 277, 10],⟨areaIndex (2,8,9),true,(99089/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[254, 263, 21, 284, 17, 276, 12],⟨areaIndex (2,7,8),true,(33819/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[6, 260, 23, 22, 7, 272, 271],⟨areaIndex (3,4,8),true,(507/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[254, 272, 278, 52, 12, 18, 286],⟨areaIndex (0,7,8),true,(131947/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(131947/1000000)⟩, ⟨areaIndex (3,4,8),true,(507/4000)⟩, ⟨areaIndex (2,7,8),true,(33819/250000)⟩,
   ⟨areaIndex (2,8,9),true,(99089/500000)⟩, ⟨areaIndex (2,7,9),true,(24753/200000)⟩, ⟨areaIndex (0,2,5),true,(12121/40000)⟩,
   ⟨areaIndex (4,5,9),false,(153961/250000)⟩, ⟨areaIndex (2,4,5),true,(170939/500000)⟩, ⟨areaIndex (0,5,7),false,(655527/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(330893/1000000)⟩, ⟨areaIndex (0,4,7),true,(144893/1000000)⟩, ⟨areaIndex (2,4,8),true,(77939/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[22, 269, 2, 53, 7, 274, 266],⟨areaIndex (4,5,7),true,(128707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[7, 262, 265, 0, 295, 6, 293],⟨areaIndex (0,2,7),true,(84669/500000)⟩⟩,
   .regular ⟨.polynomial 21,[292, 2, 271],⟨areaIndex (0,3,8),true,(317947/1000000)⟩⟩, .regular ⟨.polynomial 22,[282, 7, 267],⟨areaIndex (2,4,9),true,(61953/200000)⟩⟩,
   .regular ⟨.polynomial 23,[280, 6, 266],⟨areaIndex (2,5,7),true,(80319/250000)⟩⟩, .regular ⟨.polynomial 24,[281, 8, 265],⟨areaIndex (2,5,9),true,(192089/500000)⟩⟩,
   .regular ⟨.polynomial 5,[300, 269, 293, 2, 262],⟨areaIndex (2,4,8),true,(155879/1000000)⟩⟩, .regular ⟨.polynomial 29,[0, 283, 273],⟨areaIndex (2,4,5),true,(341879/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[4],⟨areaIndex (2,4,5),false,(138047/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[267, 30, 33, 6, 301, 290, 3],⟨areaIndex (2,8,9),true,(198187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[267, 276, 34, 297, 8, 289, 5],⟨areaIndex (2,7,8),true,(135277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,3, true⟩,[33, 280, 0, 64, 33],⟨areaIndex (2,3,7),false,(52491/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(52491/125000)⟩, ⟨areaIndex (2,7,8),true,(135277/1000000)⟩, ⟨areaIndex (2,8,9),true,(198187/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(138047/200000)⟩, ⟨areaIndex (2,4,5),true,(341879/1000000)⟩, ⟨areaIndex (2,4,8),true,(155879/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(192089/500000)⟩, ⟨areaIndex (2,5,7),true,(80319/250000)⟩, ⟨areaIndex (2,4,9),true,(61953/200000)⟩,
   ⟨areaIndex (0,3,8),true,(317947/1000000)⟩, ⟨areaIndex (0,2,7),true,(84669/500000)⟩, ⟨areaIndex (4,5,7),true,(128707/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(98963/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(317947/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(12121/40000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(4681/40000)⟩,
   ⟨areaIndex (0,7,8),false,(401411/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(20933/200000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,7),false,(52491/125000)⟩, ⟨areaIndex (2,3,8),false,(129641/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(341879/1000000)⟩, ⟨areaIndex (2,4,5),false,(138047/200000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(61953/200000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(198187/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(507/4000)⟩, ⟨areaIndex (3,5,8),true,(137283/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(128707/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state21.contains) = true := by decide +kernel
  intro e he
  exact hb22 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpmpmpStage0
