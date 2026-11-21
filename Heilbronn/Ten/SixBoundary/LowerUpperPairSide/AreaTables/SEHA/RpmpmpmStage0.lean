module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153/500)), ((21139/200000),(72207/125000)), ((25601/62500),(881577/1000000)), ((83193/200000),(907/1000)), ((334831/1000000),(190331/250000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((88603/200000),(907/1000)), ((8601/25000),(796953/1000000)), ((123501/1000000),(10861/20000)), ((18923/40000),(869817/1000000)), ((71/100),(1)), ((119863/1000000),(588689/1000000))]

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
   Bracket.fact (5,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(44655991/62500000)⟩, ⟨areaIndex (2,4,9),false,(126881821373/200000000000)⟩, ⟨areaIndex (2,3,5),false,(60119107/62500000)⟩,
   ⟨areaIndex (2,3,4),false,(131642799/200000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(167517355347/250000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(390496435619/500000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(144927592977/1000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(38673179/100000000)⟩, ⟨areaIndex (0,2,3),true,(7535972401/31250000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (44655991/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (126881821373/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (131642799/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (390496435619/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (144927592977/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (38673179/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (7535972401/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 4 2 5 7 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 0 3 7 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 3 5 0 2 4 7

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

def relation15 : Relation := .affine (2,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,5,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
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

def relation21 : Relation := .fan (0,3,8) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,4,9) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (2,5,7) 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (4,5,9) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 9 0 2 3 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,4,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,3,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,3,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def terms31 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (2,3,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,4,5) 8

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
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hbox hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   clause31_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 32, 18],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 28, 18],⟨areaIndex (0,3,8),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[39, 20, 34, 28, 8],⟨areaIndex (2,3,7),true,(98813/1000000)⟩⟩, .regular ⟨.polynomial 3,[36, 19, 35, 20, 1],⟨areaIndex (3,5,7),true,(105441/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 15, 32, 28, 5],⟨areaIndex (0,4,7),true,(97591/1000000)⟩⟩, .regular ⟨.polynomial 5,[41, 15, 34, 28, 9],⟨areaIndex (2,4,8),true,(152073/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 15, 33, 2, 5],⟨areaIndex (3,5,8),true,(26777/250000)⟩⟩, .regular ⟨.polynomial 7,[29, 36, 16, 43, 28, 2, 12],⟨areaIndex (2,7,8),true,(52971/500000)⟩⟩,
   .regular ⟨.polynomial 8,[40, 2, 24, 44, 39, 32, 11],⟨areaIndex (0,7,8),true,(28887/250000)⟩⟩, .regular ⟨.polynomial 9,[45, 5, 33, 42, 44, 29, 11],⟨areaIndex (0,4,7),true,(61751/500000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 42, 6],⟨areaIndex (0,5,7),false,(21303/31250)⟩⟩, .regular ⟨.polynomial 11,[17, 38, 4],⟨areaIndex (0,3,8),false,(680029/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(680029/1000000)⟩, ⟨areaIndex (0,5,7),false,(21303/31250)⟩, ⟨areaIndex (0,4,7),true,(61751/500000)⟩,
   ⟨areaIndex (0,7,8),true,(28887/250000)⟩, ⟨areaIndex (2,7,8),true,(52971/500000)⟩, ⟨areaIndex (3,5,8),true,(26777/250000)⟩,
   ⟨areaIndex (2,4,8),true,(152073/1000000)⟩, ⟨areaIndex (0,4,7),true,(97591/1000000)⟩, ⟨areaIndex (3,5,7),true,(105441/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(98813/1000000)⟩, ⟨areaIndex (0,3,8),false,(694137/1000000)⟩, ⟨areaIndex (0,5,7),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 3, 28],⟨areaIndex (0,3,8),true,(75387/250000)⟩⟩, .regular ⟨.polynomial 13,[40, 4, 22],⟨areaIndex (0,5,7),true,(75387/250000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 38, 33],⟨areaIndex (2,3,4),true,(284813/1000000)⟩⟩, .regular ⟨.polynomial 15,[9, 36, 28],⟨areaIndex (2,4,5),true,(338073/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[37, 8, 25],⟨areaIndex (2,5,7),true,(145971/500000)⟩⟩, .regular ⟨.polynomial 17,[29],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 18,[48],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 19,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(715187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[28, 40, 11, 53, 55, 46, 44],⟨areaIndex (2,7,9),true,(28787/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[28, 18, 8, 54, 59, 48],⟨areaIndex (2,3,7),true,(102221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[29, 16, 50, 10, 60, 4],⟨areaIndex (0,2,8),true,(12107/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(12107/100000)⟩, ⟨areaIndex (2,3,7),true,(102221/1000000)⟩, ⟨areaIndex (2,7,9),true,(28787/250000)⟩,
   ⟨areaIndex (2,4,5),false,(715187/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (2,5,9),false,(721/1000)⟩, ⟨areaIndex (2,5,7),true,(145971/500000)⟩, ⟨areaIndex (2,4,5),true,(338073/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(284813/1000000)⟩, ⟨areaIndex (0,5,7),true,(75387/250000)⟩, ⟨areaIndex (0,3,8),true,(75387/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[12, 40, 15, 56, 57, 17],⟨areaIndex (3,5,7),true,(54779/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[30, 38, 52, 54, 62, 10, 51],⟨areaIndex (2,3,8),true,(155031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[31, 39, 53, 55, 61, 50, 9],⟨areaIndex (2,7,8),true,(63909/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[16, 36, 18, 54, 60, 2],⟨areaIndex (3,5,8),true,(13703/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[31, 47, 52, 5, 9, 61, 58],⟨areaIndex (0,5,7),true,(67527/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[32, 48, 53, 6, 5, 16, 58],⟨areaIndex (0,7,8),true,(3951/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[10, 2, 51, 4, 67, 36],⟨areaIndex (0,3,8),false,(20449/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[11, 3, 52, 5, 11],⟨areaIndex (2,3,8),false,(88047/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,3, true⟩,[0, 48, 5, 9, 69, 1],⟨areaIndex (0,3,7),false,(104347/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[1, 49, 6, 10, 17, 53, 46],⟨areaIndex (4,5,7),true,(125357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[35, 45, 12, 58, 13, 16],⟨areaIndex (2,5,7),false,(153563/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[0, 44, 8, 56, 72, 41, 2],⟨areaIndex (0,3,8),false,(160077/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(160077/250000)⟩, ⟨areaIndex (2,5,7),false,(153563/250000)⟩, ⟨areaIndex (4,5,7),true,(125357/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(104347/250000)⟩, ⟨areaIndex (2,3,8),false,(88047/125000)⟩, ⟨areaIndex (0,3,8),false,(20449/31250)⟩,
   ⟨areaIndex (0,7,8),true,(3951/31250)⟩, ⟨areaIndex (0,5,7),true,(67527/200000)⟩, ⟨areaIndex (3,5,8),true,(13703/125000)⟩,
   ⟨areaIndex (2,7,8),true,(63909/500000)⟩, ⟨areaIndex (2,3,8),true,(155031/500000)⟩, ⟨areaIndex (3,5,7),true,(54779/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 45, 9, 57, 62, 11],⟨areaIndex (3,5,8),true,(121661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[37, 45, 48, 3, 73, 18, 71],⟨areaIndex (0,2,7),true,(77721/500000)⟩⟩,
   .regular ⟨.polynomial 21,[70, 8, 54],⟨areaIndex (0,3,8),true,(19527/62500)⟩⟩, .regular ⟨.polynomial 22,[63, 17, 50],⟨areaIndex (2,4,9),true,(75287/250000)⟩⟩,
   .regular ⟨.polynomial 23,[61, 13, 49],⟨areaIndex (2,5,7),true,(156909/500000)⟩⟩, .regular ⟨.polynomial 24,[7, 52, 49],⟨areaIndex (4,5,9),true,(311357/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[79, 17, 74, 68, 48],⟨areaIndex (2,3,7),true,(103349/1000000)⟩⟩, .regular ⟨.polynomial 3,[76, 59, 75, 6, 7],⟨areaIndex (3,5,7),true,(29617/250000)⟩⟩,
   .regular ⟨.polynomial 5,[80, 54, 73, 4, 48],⟨areaIndex (2,4,8),true,(154413/1000000)⟩⟩, .regular ⟨.polynomial 25,[26, 8, 78, 66, 25],⟨areaIndex (0,5,8),true,(108583/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[72, 55, 67, 2, 11],⟨areaIndex (3,5,8),true,(12301/100000)⟩⟩, .regular ⟨.polynomial 9,[83, 3, 71, 80, 9, 67, 27],⟨areaIndex (0,4,7),true,(137611/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(137611/1000000)⟩, ⟨areaIndex (3,5,8),true,(12301/100000)⟩, ⟨areaIndex (0,5,8),true,(108583/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(154413/1000000)⟩, ⟨areaIndex (3,5,7),true,(29617/250000)⟩, ⟨areaIndex (2,3,7),true,(103349/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(311357/1000000)⟩, ⟨areaIndex (2,5,7),true,(156909/500000)⟩, ⟨areaIndex (2,4,9),true,(75287/250000)⟩,
   ⟨areaIndex (0,3,8),true,(19527/62500)⟩, ⟨areaIndex (0,2,7),true,(77721/500000)⟩, ⟨areaIndex (3,5,8),true,(121661/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[85, 56, 81, 26, 29, 63, 28],⟨areaIndex (0,7,9),true,(442/3125)⟩⟩, .regular ⟨.polynomial 28,[78, 3, 62],⟨areaIndex (0,4,5),true,(294583/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[30, 71, 3],⟨areaIndex (2,3,8),false,(69099/100000)⟩⟩, .regular ⟨.polynomial 30,[8, 24, 67],⟨areaIndex (2,3,8),true,(324167/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 73, 65],⟨areaIndex (2,4,5),true,(340413/1000000)⟩⟩, .regular ⟨.polynomial 31,[13],⟨areaIndex (2,4,5),false,(174713/250000)⟩⟩,
   .regular ⟨.polynomial 17,[12],⟨areaIndex (2,5,9),false,(688643/1000000)⟩⟩, .regular ⟨.polynomial 18,[5],⟨areaIndex (0,2,5),true,(294583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[63, 75, 8, 88, 90, 81, 16],⟨areaIndex (2,7,9),true,(58893/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[63, 13, 28, 89, 94, 83],⟨areaIndex (2,3,7),true,(105791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[64, 11, 12, 19, 95, 2],⟨areaIndex (0,2,8),true,(67161/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[23, 75, 29, 91, 92, 12],⟨areaIndex (3,5,7),true,(14833/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(14833/125000)⟩, ⟨areaIndex (0,2,8),true,(67161/500000)⟩, ⟨areaIndex (2,3,7),true,(105791/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(58893/500000)⟩, ⟨areaIndex (0,2,5),true,(294583/1000000)⟩, ⟨areaIndex (2,5,9),false,(688643/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(174713/250000)⟩, ⟨areaIndex (2,4,5),true,(340413/1000000)⟩, ⟨areaIndex (2,3,8),true,(324167/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(69099/100000)⟩, ⟨areaIndex (0,4,5),true,(294583/1000000)⟩, ⟨areaIndex (0,7,9),true,(442/3125)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[65, 73, 14, 89, 22, 84, 19],⟨areaIndex (2,7,8),true,(66157/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[65, 72, 12, 13, 5, 7, 6],⟨areaIndex (2,5,7),false,(118457/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[65, 81, 86, 4, 6, 95, 12],⟨areaIndex (0,5,7),true,(351017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[66, 82, 87, 5, 4, 24, 92],⟨areaIndex (0,7,8),true,(64921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[44, 17, 85, 12, 101, 70],⟨areaIndex (0,3,8),false,(31891/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,3, true⟩,[14, 81, 4, 7, 102, 0],⟨areaIndex (0,3,7),false,(397387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[15, 82, 5, 8, 13, 86, 79],⟨areaIndex (4,5,7),true,(126299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[5, 76, 6, 88, 104, 73, 1],⟨areaIndex (0,3,8),false,(628273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 77, 7, 89, 94, 8],⟨areaIndex (3,5,8),true,(127603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[69, 77, 80, 2, 105, 13, 103],⟨areaIndex (0,2,7),true,(157471/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[102, 6, 86],⟨areaIndex (0,3,8),true,(157921/500000)⟩⟩, .regular ⟨.polynomial 22,[95, 14, 82],⟨areaIndex (2,4,9),true,(151893/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(151893/500000)⟩, ⟨areaIndex (0,3,8),true,(157921/500000)⟩, ⟨areaIndex (0,2,7),true,(157471/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(127603/1000000)⟩, ⟨areaIndex (0,3,8),false,(628273/1000000)⟩, ⟨areaIndex (4,5,7),true,(126299/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(397387/1000000)⟩, ⟨areaIndex (0,3,8),false,(31891/50000)⟩, ⟨areaIndex (0,7,8),true,(64921/500000)⟩,
   ⟨areaIndex (0,5,7),true,(351017/1000000)⟩, ⟨areaIndex (2,5,7),false,(118457/200000)⟩, ⟨areaIndex (2,7,8),true,(66157/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 23,[93, 11, 81],⟨areaIndex (2,5,7),true,(159157/500000)⟩⟩, .regular ⟨.polynomial 24,[6, 84, 81],⟨areaIndex (4,5,9),true,(312299/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[107, 90, 106, 5, 6],⟨areaIndex (3,5,7),true,(121617/1000000)⟩⟩, .regular ⟨.polynomial 5,[111, 85, 104, 3, 79],⟨areaIndex (2,4,8),true,(38673/250000)⟩⟩,
   .regular ⟨.polynomial 25,[20, 7, 109, 97, 56],⟨areaIndex (0,5,8),true,(112603/1000000)⟩⟩, .regular ⟨.polynomial 26,[103, 86, 98, 2, 15],⟨areaIndex (3,5,8),true,(128067/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[114, 3, 102, 111, 8, 98, 58],⟨areaIndex (0,4,7),true,(69581/500000)⟩⟩, .regular ⟨.polynomial 27,[116, 87, 112, 22, 23, 94, 59],⟨areaIndex (0,7,9),true,(145057/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[109, 3, 93],⟨areaIndex (0,4,5),true,(298603/1000000)⟩⟩, .regular ⟨.polynomial 29,[61, 102, 3],⟨areaIndex (2,3,8),false,(685933/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 103, 95],⟨areaIndex (2,4,5),true,(85173/250000)⟩⟩, .regular ⟨.polynomial 31,[11],⟨areaIndex (2,4,5),false,(348107/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(348107/500000)⟩, ⟨areaIndex (2,4,5),true,(85173/250000)⟩, ⟨areaIndex (2,3,8),false,(685933/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(298603/1000000)⟩, ⟨areaIndex (0,7,9),true,(145057/1000000)⟩, ⟨areaIndex (0,4,7),true,(69581/500000)⟩,
   ⟨areaIndex (3,5,8),true,(128067/1000000)⟩, ⟨areaIndex (0,5,8),true,(112603/1000000)⟩, ⟨areaIndex (2,4,8),true,(38673/250000)⟩,
   ⟨areaIndex (3,5,7),true,(121617/1000000)⟩, ⟨areaIndex (4,5,9),true,(312299/1000000)⟩, ⟨areaIndex (2,5,7),true,(159157/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[10],⟨areaIndex (2,5,9),false,(687701/1000000)⟩⟩, .regular ⟨.polynomial 18,[4],⟨areaIndex (0,2,5),true,(298603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[93, 105, 7, 118, 120, 111, 14],⟨areaIndex (2,7,9),true,(1181/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[93, 12, 24, 119, 124, 113],⟨areaIndex (2,3,7),true,(106653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[94, 10, 11, 17, 125, 2],⟨areaIndex (0,2,8),true,(138007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[21, 105, 25, 121, 122, 11],⟨areaIndex (3,5,7),true,(60843/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[95, 103, 13, 119, 20, 114, 17],⟨areaIndex (2,7,8),true,(133219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[95, 102, 11, 12, 5, 7, 6],⟨areaIndex (2,5,7),false,(589751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[95, 111, 116, 4, 6, 125, 11],⟨areaIndex (0,5,7),true,(354469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[96, 112, 117, 5, 4, 22, 122],⟨areaIndex (0,7,8),true,(32711/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,3, true⟩,[12, 110, 3, 6, 131, 26],⟨areaIndex (0,3,7),false,(3107/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[13, 111, 4, 7, 12, 115, 108],⟨areaIndex (4,5,7),true,(63291/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(63291/500000)⟩, ⟨areaIndex (0,3,7),false,(3107/8000)⟩, ⟨areaIndex (0,7,8),true,(32711/250000)⟩,
   ⟨areaIndex (0,5,7),true,(354469/1000000)⟩, ⟨areaIndex (2,5,7),false,(589751/1000000)⟩, ⟨areaIndex (2,7,8),true,(133219/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(60843/500000)⟩, ⟨areaIndex (0,2,8),true,(138007/1000000)⟩, ⟨areaIndex (2,3,7),true,(106653/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(1181/10000)⟩, ⟨areaIndex (0,2,5),true,(298603/1000000)⟩, ⟨areaIndex (2,5,9),false,(687701/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[4, 105, 5, 117, 133, 102, 1],⟨areaIndex (0,3,8),false,(62577/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 106, 6, 118, 123, 7],⟨areaIndex (3,5,8),true,(32157/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[98, 106, 109, 2, 134, 12, 132],⟨areaIndex (0,2,7),true,(78997/500000)⟩⟩, .regular ⟨.polynomial 21,[131, 5, 115],⟨areaIndex (0,3,8),true,(79211/250000)⟩⟩,
   .regular ⟨.polynomial 22,[124, 13, 111],⟨areaIndex (2,4,9),true,(3041/10000)⟩⟩, .regular ⟨.polynomial 23,[122, 10, 110],⟨areaIndex (2,5,7),true,(319219/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 113, 110],⟨areaIndex (4,5,9),true,(156291/500000)⟩⟩, .regular ⟨.polynomial 3,[136, 119, 135, 5, 6],⟨areaIndex (3,5,7),true,(7641/62500)⟩⟩,
   .regular ⟨.polynomial 5,[140, 114, 133, 3, 108],⟨areaIndex (2,4,8),true,(6189/40000)⟩⟩, .regular ⟨.polynomial 25,[19, 7, 138, 126, 85],⟨areaIndex (0,5,8),true,(56753/500000)⟩⟩,
   .regular ⟨.polynomial 26,[132, 115, 127, 2, 14],⟨areaIndex (3,5,8),true,(64359/500000)⟩⟩, .regular ⟨.polynomial 9,[143, 3, 131, 140, 8, 127, 87],⟨areaIndex (0,4,7),true,(4359/31250)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(4359/31250)⟩, ⟨areaIndex (3,5,8),true,(64359/500000)⟩, ⟨areaIndex (0,5,8),true,(56753/500000)⟩,
   ⟨areaIndex (2,4,8),true,(6189/40000)⟩, ⟨areaIndex (3,5,7),true,(7641/62500)⟩, ⟨areaIndex (4,5,9),true,(156291/500000)⟩,
   ⟨areaIndex (2,5,7),true,(319219/1000000)⟩, ⟨areaIndex (2,4,9),true,(3041/10000)⟩, ⟨areaIndex (0,3,8),true,(79211/250000)⟩,
   ⟨areaIndex (0,2,7),true,(78997/500000)⟩, ⟨areaIndex (3,5,8),true,(32157/250000)⟩, ⟨areaIndex (0,3,8),false,(62577/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 27,[145, 116, 141, 21, 22, 123, 88],⟨areaIndex (0,7,9),true,(145709/1000000)⟩⟩, .regular ⟨.polynomial 28,[138, 3, 122],⟨areaIndex (0,4,5),true,(149753/500000)⟩⟩,
   .regular ⟨.polynomial 29,[90, 131, 3],⟨areaIndex (2,3,8),false,(342641/500000)⟩⟩, .regular ⟨.polynomial 15,[6, 132, 124],⟨areaIndex (2,4,5),true,(13629/40000)⟩⟩,
   .regular ⟨.polynomial 31,[11],⟨areaIndex (2,4,5),false,(6959/10000)⟩⟩, .regular ⟨.polynomial 17,[10],⟨areaIndex (2,5,9),false,(343709/500000)⟩⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (0,2,5),true,(149753/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[122, 134, 7, 147, 149, 140, 14],⟨areaIndex (2,7,9),true,(118137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[122, 12, 23, 148, 153, 142],⟨areaIndex (2,3,7),true,(106829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[123, 10, 11, 17, 154, 2],⟨areaIndex (0,2,8),true,(3473/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[21, 134, 24, 150, 151, 11],⟨areaIndex (3,5,7),true,(122269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[124, 132, 13, 148, 20, 143, 17],⟨areaIndex (2,7,8),true,(133417/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(133417/1000000)⟩, ⟨areaIndex (3,5,7),true,(122269/1000000)⟩, ⟨areaIndex (0,2,8),true,(3473/25000)⟩,
   ⟨areaIndex (2,3,7),true,(106829/1000000)⟩, ⟨areaIndex (2,7,9),true,(118137/1000000)⟩, ⟨areaIndex (0,2,5),true,(149753/500000)⟩,
   ⟨areaIndex (2,5,9),false,(343709/500000)⟩, ⟨areaIndex (2,4,5),false,(6959/10000)⟩, ⟨areaIndex (2,4,5),true,(13629/40000)⟩,
   ⟨areaIndex (2,3,8),false,(342641/500000)⟩, ⟨areaIndex (0,4,5),true,(149753/500000)⟩, ⟨areaIndex (0,7,9),true,(145709/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[124, 131, 11, 12, 5, 7, 6],⟨areaIndex (2,5,7),false,(9209/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[124, 140, 145, 4, 6, 154, 11],⟨areaIndex (0,5,7),true,(88811/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[125, 141, 146, 5, 4, 22, 151],⟨areaIndex (0,7,8),true,(26223/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,3, true⟩,[12, 139, 3, 6, 160, 26],⟨areaIndex (0,3,7),false,(386289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[13, 140, 4, 7, 12, 144, 137],⟨areaIndex (4,5,7),true,(63309/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[4, 134, 5, 146, 162, 131, 1],⟨areaIndex (0,3,8),false,(625279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 135, 6, 147, 152, 7],⟨areaIndex (3,5,8),true,(64401/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[127, 135, 138, 2, 163, 12, 161],⟨areaIndex (0,2,7),true,(158111/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[160, 5, 144],⟨areaIndex (0,3,8),true,(63423/200000)⟩⟩, .regular ⟨.polynomial 22,[153, 13, 140],⟨areaIndex (2,4,9),true,(304137/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[151, 10, 139],⟨areaIndex (2,5,7),true,(319417/1000000)⟩⟩, .regular ⟨.polynomial 24,[6, 142, 139],⟨areaIndex (4,5,9),true,(156309/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(156309/500000)⟩, ⟨areaIndex (2,5,7),true,(319417/1000000)⟩, ⟨areaIndex (2,4,9),true,(304137/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(63423/200000)⟩, ⟨areaIndex (0,2,7),true,(158111/1000000)⟩, ⟨areaIndex (3,5,8),true,(64401/500000)⟩,
   ⟨areaIndex (0,3,8),false,(625279/1000000)⟩, ⟨areaIndex (4,5,7),true,(63309/500000)⟩, ⟨areaIndex (0,3,7),false,(386289/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(26223/200000)⟩, ⟨areaIndex (0,5,7),true,(88811/250000)⟩, ⟨areaIndex (2,5,7),false,(9209/15625)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 3,[165, 148, 164, 5, 6],⟨areaIndex (3,5,7),true,(61189/500000)⟩⟩, .regular ⟨.polynomial 5,[169, 143, 162, 3, 137],⟨areaIndex (2,4,8),true,(154729/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 7, 167, 155, 114],⟨areaIndex (0,5,8),true,(28423/250000)⟩⟩, .regular ⟨.polynomial 26,[161, 144, 156, 2, 14],⟨areaIndex (3,5,8),true,(128819/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[172, 3, 160, 169, 8, 156, 116],⟨areaIndex (0,4,7),true,(4361/31250)⟩⟩, .regular ⟨.polynomial 27,[174, 145, 170, 21, 22, 152, 117],⟨areaIndex (0,7,9),true,(14583/100000)⟩⟩,
   .regular ⟨.polynomial 28,[167, 3, 151],⟨areaIndex (0,4,5),true,(74923/250000)⟩⟩, .regular ⟨.polynomial 29,[119, 160, 3],⟨areaIndex (2,3,8),false,(685181/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 161, 153],⟨areaIndex (2,4,5),true,(340729/1000000)⟩⟩, .regular ⟨.polynomial 31,[11],⟨areaIndex (2,4,5),false,(695863/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[10],⟨areaIndex (2,5,9),false,(343691/500000)⟩⟩, .regular ⟨.polynomial 18,[4],⟨areaIndex (0,2,5),true,(74923/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(74923/250000)⟩, ⟨areaIndex (2,5,9),false,(343691/500000)⟩, ⟨areaIndex (2,4,5),false,(695863/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(340729/1000000)⟩, ⟨areaIndex (2,3,8),false,(685181/1000000)⟩, ⟨areaIndex (0,4,5),true,(74923/250000)⟩,
   ⟨areaIndex (0,7,9),true,(14583/100000)⟩, ⟨areaIndex (0,4,7),true,(4361/31250)⟩, ⟨areaIndex (3,5,8),true,(128819/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(28423/250000)⟩, ⟨areaIndex (2,4,8),true,(154729/1000000)⟩, ⟨areaIndex (3,5,7),true,(61189/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[151, 163, 7, 176, 178, 169, 14],⟨areaIndex (2,7,9),true,(59071/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[151, 12, 23, 177, 182, 171],⟨areaIndex (2,3,7),true,(53431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[152, 10, 11, 17, 183, 2],⟨areaIndex (0,2,8),true,(13913/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[21, 163, 24, 179, 180, 11],⟨areaIndex (3,5,7),true,(6119/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[153, 161, 13, 177, 20, 172, 17],⟨areaIndex (2,7,8),true,(133461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[153, 160, 11, 12, 5, 7, 6],⟨areaIndex (2,5,7),false,(589323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[153, 169, 174, 4, 6, 183, 11],⟨areaIndex (0,5,7),true,(88851/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[154, 170, 175, 5, 4, 22, 180],⟨areaIndex (0,7,8),true,(131183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,3, true⟩,[12, 168, 3, 6, 189, 26],⟨areaIndex (0,3,7),false,(77177/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[13, 169, 4, 7, 12, 173, 166],⟨areaIndex (4,5,7),true,(3957/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[4, 163, 5, 175, 191, 160, 1],⟨areaIndex (0,3,8),false,(78149/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 164, 6, 176, 181, 7],⟨areaIndex (3,5,8),true,(128831/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(128831/1000000)⟩, ⟨areaIndex (0,3,8),false,(78149/125000)⟩, ⟨areaIndex (4,5,7),true,(3957/31250)⟩,
   ⟨areaIndex (0,3,7),false,(77177/200000)⟩, ⟨areaIndex (0,7,8),true,(131183/1000000)⟩, ⟨areaIndex (0,5,7),true,(88851/250000)⟩,
   ⟨areaIndex (2,5,7),false,(589323/1000000)⟩, ⟨areaIndex (2,7,8),true,(133461/1000000)⟩, ⟨areaIndex (3,5,7),true,(6119/50000)⟩,
   ⟨areaIndex (0,2,8),true,(13913/100000)⟩, ⟨areaIndex (2,3,7),true,(53431/500000)⟩, ⟨areaIndex (2,7,9),true,(59071/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[156, 164, 167, 2, 192, 12, 190],⟨areaIndex (0,2,7),true,(19767/125000)⟩⟩, .regular ⟨.polynomial 21,[189, 5, 173],⟨areaIndex (0,3,8),true,(317183/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[182, 13, 169],⟨areaIndex (2,4,9),true,(152071/500000)⟩⟩, .regular ⟨.polynomial 23,[180, 10, 168],⟨areaIndex (2,5,7),true,(319461/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 171, 168],⟨areaIndex (4,5,9),true,(19539/62500)⟩⟩, .regular ⟨.polynomial 3,[194, 177, 193, 5, 6],⟨areaIndex (3,5,7),true,(122399/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[18, 6, 195, 183, 142],⟨areaIndex (0,5,8),true,(1777/15625)⟩⟩, .regular ⟨.polynomial 26,[189, 172, 184, 1, 13],⟨areaIndex (3,5,8),true,(64417/500000)⟩⟩,
   .regular ⟨.polynomial 9,[200, 2, 188, 197, 7, 184, 144],⟨areaIndex (0,4,7),true,(139563/1000000)⟩⟩, .regular ⟨.polynomial 27,[202, 173, 198, 20, 21, 180, 145],⟨areaIndex (0,7,9),true,(145853/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[195, 3, 179],⟨areaIndex (0,4,5),true,(18733/62500)⟩⟩, .regular ⟨.polynomial 29,[147, 188, 3],⟨areaIndex (2,3,8),false,(342583/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(342583/500000)⟩, ⟨areaIndex (0,4,5),true,(18733/62500)⟩, ⟨areaIndex (0,7,9),true,(145853/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(139563/1000000)⟩, ⟨areaIndex (3,5,8),true,(64417/500000)⟩, ⟨areaIndex (0,5,8),true,(1777/15625)⟩,
   ⟨areaIndex (3,5,7),true,(122399/1000000)⟩, ⟨areaIndex (4,5,9),true,(19539/62500)⟩, ⟨areaIndex (2,5,7),true,(319461/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(152071/500000)⟩, ⟨areaIndex (0,3,8),true,(317183/1000000)⟩, ⟨areaIndex (0,2,7),true,(19767/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 31,[9],⟨areaIndex (2,4,5),false,(347929/500000)⟩⟩, .regular ⟨.polynomial 17,[8],⟨areaIndex (2,5,9),false,(42961/62500)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (0,2,5),true,(18733/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[177, 9, 20, 203, 208, 197],⟨areaIndex (2,3,7),true,(26717/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[178, 8, 9, 14, 209, 1],⟨areaIndex (0,2,8),true,(17397/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[18, 189, 21, 205, 206, 9],⟨areaIndex (3,5,7),true,(153/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[179, 187, 11, 203, 17, 198, 14],⟨areaIndex (2,7,8),true,(133471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[179, 186, 9, 10, 4, 6, 5],⟨areaIndex (2,5,7),false,(117863/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[179, 195, 200, 4, 5, 209, 9],⟨areaIndex (0,5,7),true,(71087/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[180, 196, 201, 5, 4, 19, 206],⟨areaIndex (0,7,8),true,(131199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,3, true⟩,[10, 194, 3, 6, 215, 23],⟨areaIndex (0,3,7),false,(385813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[11, 195, 4, 7, 38, 199, 192],⟨areaIndex (4,5,7),true,(1013/8000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(1013/8000)⟩, ⟨areaIndex (0,3,7),false,(385813/1000000)⟩, ⟨areaIndex (0,7,8),true,(131199/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(71087/200000)⟩, ⟨areaIndex (2,5,7),false,(117863/200000)⟩, ⟨areaIndex (2,7,8),true,(133471/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(153/1250)⟩, ⟨areaIndex (0,2,8),true,(17397/125000)⟩, ⟨areaIndex (2,3,7),true,(26717/250000)⟩,
   ⟨areaIndex (0,2,5),true,(18733/62500)⟩, ⟨areaIndex (2,5,9),false,(42961/62500)⟩, ⟨areaIndex (2,4,5),false,(347929/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[4, 189, 5, 201, 217, 186, 1],⟨areaIndex (0,3,8),false,(625177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 190, 6, 202, 207, 7],⟨areaIndex (3,5,8),true,(32209/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[182, 190, 193, 2, 218, 11, 216],⟨areaIndex (0,2,7),true,(7907/50000)⟩⟩, .regular ⟨.polynomial 21,[215, 5, 199],⟨areaIndex (0,3,8),true,(317199/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 9, 200],⟨areaIndex (2,3,8),true,(333339/1000000)⟩⟩, .regular ⟨.polynomial 23,[206, 10, 194],⟨areaIndex (2,5,7),true,(319471/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 197, 194],⟨areaIndex (4,5,9),true,(2501/8000)⟩⟩, .regular ⟨.polynomial 3,[220, 203, 219, 5, 6],⟨areaIndex (3,5,7),true,(122403/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[17, 6, 221, 209, 168],⟨areaIndex (0,5,8),true,(22747/200000)⟩⟩, .regular ⟨.polynomial 9,[225, 1, 213, 222, 6, 209, 169],⟨areaIndex (0,4,7),true,(27913/200000)⟩⟩,
   .regular ⟨.polynomial 27,[227, 198, 223, 45, 19, 205, 170],⟨areaIndex (0,7,9),true,(145857/1000000)⟩⟩, .regular ⟨.polynomial 28,[220, 2, 204],⟨areaIndex (0,4,5),true,(59947/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(59947/200000)⟩, ⟨areaIndex (0,7,9),true,(145857/1000000)⟩, ⟨areaIndex (0,4,7),true,(27913/200000)⟩,
   ⟨areaIndex (0,5,8),true,(22747/200000)⟩, ⟨areaIndex (3,5,7),true,(122403/1000000)⟩, ⟨areaIndex (4,5,9),true,(2501/8000)⟩,
   ⟨areaIndex (2,5,7),true,(319471/1000000)⟩, ⟨areaIndex (2,3,8),true,(333339/1000000)⟩, ⟨areaIndex (0,3,8),true,(317199/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(7907/50000)⟩, ⟨areaIndex (3,5,8),true,(32209/250000)⟩, ⟨areaIndex (0,3,8),false,(625177/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 17,[5],⟨areaIndex (2,5,9),false,(5499/8000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (0,2,5),true,(59947/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[200, 6, 17, 226, 231, 220],⟨areaIndex (2,3,7),true,(106869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[201, 13, 6, 11, 232, 1],⟨areaIndex (0,2,8),true,(69593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[201, 209, 7, 225, 13, 220, 10],⟨areaIndex (2,7,8),true,(133473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[201, 208, 6, 7, 3, 28, 4],⟨areaIndex (2,5,7),false,(294657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[201, 217, 222, 3, 2, 14, 227],⟨areaIndex (0,7,8),true,(131203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[179, 17, 220, 14, 5, 232],⟨areaIndex (0,5,8),true,(14217/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 209, 3, 221, 226, 12],⟨areaIndex (3,5,8),true,(128837/1000000)⟩⟩, .regular ⟨.polynomial 21,[233, 2, 217],⟨areaIndex (0,3,8),true,(317203/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[231, 2, 215],⟨areaIndex (0,4,5),true,(37467/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(37467/125000)⟩, ⟨areaIndex (0,3,8),true,(317203/1000000)⟩, ⟨areaIndex (3,5,8),true,(128837/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(14217/125000)⟩, ⟨areaIndex (0,7,8),true,(131203/1000000)⟩, ⟨areaIndex (2,5,7),false,(294657/500000)⟩,
   ⟨areaIndex (2,7,8),true,(133473/1000000)⟩, ⟨areaIndex (0,2,8),true,(69593/500000)⟩, ⟨areaIndex (2,3,7),true,(106869/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(59947/200000)⟩, ⟨areaIndex (2,5,9),false,(5499/8000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(317203/1000000)⟩, ⟨areaIndex (0,4,5),true,(37467/125000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(14217/125000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(128837/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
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
  have hsub : exported.all (state16.contains) = true := by decide +kernel
  intro e he
  exact hb17 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpmpmStage0
