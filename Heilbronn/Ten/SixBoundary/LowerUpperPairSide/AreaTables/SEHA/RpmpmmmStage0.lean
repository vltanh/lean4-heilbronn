module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153/500)), ((21139/200000),(72207/125000)), ((25601/62500),(881577/1000000)), ((83193/200000),(907/1000)), ((334831/1000000),(135963/200000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105469/200000),(907/1000)), ((36901/100000),(159251/200000)), ((123501/1000000),(93697/200000)), ((486017/1000000),(863199/1000000)), ((71/100),(1)), ((119863/1000000),(66013/125000))]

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
   Bracket.fact (5,8,9) false, Bracket.fact (1,3,7) true, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(550549131153/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(60119107/62500000)⟩,
   ⟨areaIndex (0,4,5),false,(119666066931/200000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(36058273/100000000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(8543759231/25000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(57086237/200000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(165263751287/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(38673179/100000000)⟩, ⟨areaIndex (0,2,3),true,(7535972401/31250000000)⟩]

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
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (550549131153/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (36058273/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (8543759231/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (57086237/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (165263751287/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation2 : Relation := .fan (3,5,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,5,9) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,5,7,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,5,7,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,3,7,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,3,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,0,2,3,5⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,0,3,5,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 4 2 3 5 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 4 5 7 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 7 2 3 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 3 5 0 2 4 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 3 5 0 4 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 4 9 0 3 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,5,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (3,4,7,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (4,5,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (5,7,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,3,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,4,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (3,8,9) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (5,7,9) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 0 8 2 3 5 9

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 3 5 0 2 4 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 3 5 0 4 7 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 4 7 2 3 5 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 8 9 0 2 3 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,3,4,5)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,3,4,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,3,4,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (3,5,8,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (3,7,8,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def terms47 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-1),[(0,2,4),(0,4,7)]), ((-1023/1000),[(0,2,4)]), ((1023/1000),[(0,2,7)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 2) (c := 9) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation50 : Relation := .fan (0,5,7) 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,3,5,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hbox hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   clause47_holds S hbox hs,
   clause48_holds S hs,
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 29, 16],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 25, 16],⟨areaIndex (0,3,8),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 18, 14],⟨areaIndex (5,7,9),false,(628107/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 18, 9],⟨areaIndex (3,8,9),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 18, 34, 24, 6],⟨areaIndex (0,3,9),true,(60271/250000)⟩⟩, .regular ⟨.polynomial 5,[35, 18, 34, 20, 3],⟨areaIndex (3,5,7),true,(105441/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[35, 20, 1, 0, 11],⟨areaIndex (3,7,9),true,(102213/1000000)⟩⟩, .regular ⟨.polynomial 7,[22, 0, 21, 20, 3],⟨areaIndex (3,5,7),true,(11789/100000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 17, 33, 25, 9],⟨areaIndex (0,4,7),true,(13243/125000)⟩⟩, .regular ⟨.polynomial 9,[39, 17, 33, 1, 8],⟨areaIndex (3,5,8),true,(13597/125000)⟩⟩,
   .regular ⟨.polynomial 10,[40, 17, 33, 2, 10],⟨areaIndex (0,5,7),true,(145027/500000)⟩⟩, .regular ⟨.polynomial 11,[41, 17, 34, 1, 11],⟨areaIndex (0,5,8),true,(63729/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(63729/500000)⟩, ⟨areaIndex (0,5,7),true,(145027/500000)⟩, ⟨areaIndex (3,5,8),true,(13597/125000)⟩,
   ⟨areaIndex (0,4,7),true,(13243/125000)⟩, ⟨areaIndex (3,5,7),true,(11789/100000)⟩, ⟨areaIndex (3,7,9),true,(102213/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(105441/1000000)⟩, ⟨areaIndex (0,3,9),true,(60271/250000)⟩, ⟨areaIndex (3,8,9),false,(628107/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(628107/1000000)⟩, ⟨areaIndex (0,3,8),false,(694137/1000000)⟩, ⟨areaIndex (0,5,7),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[4, 18, 26, 20, 9],⟨areaIndex (3,5,8),true,(120211/1000000)⟩⟩, .regular ⟨.polynomial 13,[45, 27, 36, 33, 17],⟨areaIndex (2,5,9),true,(62299/500000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 20, 37, 25, 14],⟨areaIndex (0,8,9),true,(75557/500000)⟩⟩, .regular ⟨.polynomial 15,[29, 49, 1, 46, 35, 42, 17],⟨areaIndex (0,4,9),true,(42871/125000)⟩⟩,
   .regular ⟨.polynomial 16,[24, 0, 22, 7, 23, 42, 19],⟨areaIndex (7,8,9),true,(113141/1000000)⟩⟩, .regular ⟨.polynomial 17,[31, 50, 3, 46, 37, 6, 19],⟨areaIndex (0,7,9),true,(6373/40000)⟩⟩,
   .regular ⟨.polynomial 18,[52, 32, 37, 48, 50, 36, 20],⟨areaIndex (0,4,9),true,(35511/100000)⟩⟩, .regular ⟨.polynomial 19,[45, 33, 4, 37, 0, 6, 24],⟨areaIndex (4,8,9),true,(689/5000)⟩⟩,
   .regular ⟨.polynomial 20,[49, 0, 33, 1, 48, 29, 21],⟨areaIndex (0,7,8),true,(16299/125000)⟩⟩, .regular ⟨.polynomial 21,[26, 9, 8],⟨areaIndex (0,3,8),false,(158117/250000)⟩⟩,
   .regular ⟨.polynomial 22,[51, 1, 35],⟨areaIndex (0,3,8),true,(39549/125000)⟩⟩, .regular ⟨.polynomial 23,[49, 11, 33],⟨areaIndex (0,4,5),true,(156729/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(156729/500000)⟩, ⟨areaIndex (0,3,8),true,(39549/125000)⟩, ⟨areaIndex (0,3,8),false,(158117/250000)⟩,
   ⟨areaIndex (0,7,8),true,(16299/125000)⟩, ⟨areaIndex (4,8,9),true,(689/5000)⟩, ⟨areaIndex (0,4,9),true,(35511/100000)⟩,
   ⟨areaIndex (0,7,9),true,(6373/40000)⟩, ⟨areaIndex (7,8,9),true,(113141/1000000)⟩, ⟨areaIndex (0,4,9),true,(42871/125000)⟩,
   ⟨areaIndex (0,8,9),true,(75557/500000)⟩, ⟨areaIndex (2,5,9),true,(62299/500000)⟩, ⟨areaIndex (3,5,8),true,(120211/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[12, 3, 32],⟨areaIndex (0,5,7),true,(7017/20000)⟩⟩, .regular ⟨.polynomial 25,[42, 18, 34],⟨areaIndex (3,4,9),true,(288213/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[36, 6, 32],⟨areaIndex (4,5,9),true,(1619/5000)⟩⟩, .regular ⟨.polynomial 27,[35, 33, 10],⟨areaIndex (5,7,9),true,(299141/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[46],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 28,[43],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (0,2,5),true,(156729/500000)⟩⟩, .regular ⟨.polynomial 30,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[37, 24, 7, 61, 64, 52, 18],⟨areaIndex (2,7,9),true,(48169/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,3,9, true⟩,[38, 25, 8, 62, 28, 47],⟨areaIndex (3,7,9),true,(105623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,5,9, true⟩,[39, 26, 9, 63, 57, 5],⟨areaIndex (5,7,9),false,(550233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[40, 22, 23, 12, 30, 58],⟨areaIndex (0,8,9),true,(32907/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(32907/200000)⟩, ⟨areaIndex (5,7,9),false,(550233/1000000)⟩, ⟨areaIndex (3,7,9),true,(105623/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(48169/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(156729/500000)⟩,
   ⟨areaIndex (3,4,5),false,(186137/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (5,7,9),true,(299141/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(1619/5000)⟩, ⟨areaIndex (3,4,9),true,(288213/1000000)⟩, ⟨areaIndex (0,5,7),true,(7017/20000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[41, 23, 24, 13, 68, 56, 22],⟨areaIndex (2,8,9),true,(52179/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[15, 50, 16, 66, 67, 24],⟨areaIndex (3,5,7),true,(29931/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[41, 48, 26, 64, 33, 12, 52],⟨areaIndex (3,8,9),true,(321521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[42, 49, 27, 65, 21, 48, 11],⟨areaIndex (7,8,9),true,(2707/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,5, true⟩,[41, 49, 6, 57, 70, 16, 63],⟨areaIndex (0,5,7),true,(3857/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[42, 50, 7, 58, 18, 67, 5],⟨areaIndex (0,7,8),true,(142819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[13, 14, 8, 4, 77, 11, 74],⟨areaIndex (0,2,7),true,(35777/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[14, 49, 4, 30, 78, 12, 75],⟨areaIndex (0,2,8),true,(100277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[15, 50, 5, 31, 74, 67],⟨areaIndex (0,5,8),true,(137063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[16, 51, 6, 32, 16],⟨areaIndex (3,8,9),false,(286963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[0, 6, 12, 59, 33, 60],⟨areaIndex (3,5,7),true,(6729/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[1, 7, 13, 60, 65, 57, 20],⟨areaIndex (4,5,7),true,(130399/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(130399/1000000)⟩, ⟨areaIndex (3,5,7),true,(6729/50000)⟩, ⟨areaIndex (3,8,9),false,(286963/500000)⟩,
   ⟨areaIndex (0,5,8),true,(137063/1000000)⟩, ⟨areaIndex (0,2,8),true,(100277/500000)⟩, ⟨areaIndex (0,2,7),true,(35777/200000)⟩,
   ⟨areaIndex (0,7,8),true,(142819/1000000)⟩, ⟨areaIndex (0,5,7),true,(3857/10000)⟩, ⟨areaIndex (7,8,9),true,(2707/20000)⟩,
   ⟨areaIndex (3,8,9),true,(321521/1000000)⟩, ⟨areaIndex (3,5,7),true,(29931/250000)⟩, ⟨areaIndex (2,8,9),true,(52179/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[13, 8, 54, 56, 1, 62],⟨areaIndex (3,5,8),true,(70023/500000)⟩⟩, .regular ⟨.polynomial 31,[78, 7, 62],⟨areaIndex (0,3,8),true,(328819/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[76, 5, 60],⟨areaIndex (0,4,5),true,(323063/1000000)⟩⟩, .regular ⟨.polynomial 2,[22, 4, 17],⟨areaIndex (5,7,9),false,(273467/500000)⟩⟩,
   .regular ⟨.polynomial 3,[23, 3, 58],⟨areaIndex (3,8,9),false,(554091/1000000)⟩⟩, .regular ⟨.polynomial 33,[66, 19, 13],⟨areaIndex (3,8,9),true,(333973/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[62, 60, 14],⟨areaIndex (5,7,9),true,(6427/20000)⟩⟩, .regular ⟨.polynomial 35,[90, 8, 84, 76, 60],⟨areaIndex (2,3,7),true,(22041/200000)⟩⟩,
   .regular ⟨.polynomial 4,[91, 70, 86, 76, 24],⟨areaIndex (0,3,9),true,(255679/1000000)⟩⟩, .regular ⟨.polynomial 6,[86, 71, 0, 10, 62],⟨areaIndex (3,7,9),true,(112427/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 0, 72, 71, 5],⟨areaIndex (3,5,7),true,(72449/500000)⟩⟩, .regular ⟨.polynomial 11,[89, 65, 82, 10, 30],⟨areaIndex (0,5,8),true,(2923/20000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(2923/20000)⟩, ⟨areaIndex (3,5,7),true,(72449/500000)⟩, ⟨areaIndex (3,7,9),true,(112427/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(255679/1000000)⟩, ⟨areaIndex (2,3,7),true,(22041/200000)⟩, ⟨areaIndex (5,7,9),true,(6427/20000)⟩,
   ⟨areaIndex (3,8,9),true,(333973/1000000)⟩, ⟨areaIndex (3,8,9),false,(554091/1000000)⟩, ⟨areaIndex (5,7,9),false,(273467/500000)⟩,
   ⟨areaIndex (0,4,5),true,(323063/1000000)⟩, ⟨areaIndex (0,3,8),true,(328819/1000000)⟩, ⟨areaIndex (3,5,8),true,(70023/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[81, 66, 46, 11, 31],⟨areaIndex (2,5,8),true,(26041/250000)⟩⟩, .regular ⟨.polynomial 12,[2, 67, 75, 69, 9],⟨areaIndex (3,5,8),true,(28529/200000)⟩⟩,
   .regular ⟨.polynomial 17,[76, 19, 48, 91, 82, 21, 30],⟨areaIndex (0,7,9),true,(189199/1000000)⟩⟩, .regular ⟨.polynomial 37,[77, 19, 49, 13, 83, 3, 31],⟨areaIndex (0,8,9),true,(53403/250000)⟩⟩,
   .regular ⟨.polynomial 38,[98, 2, 90, 85, 20, 82, 69],⟨areaIndex (2,4,8),true,(157201/1000000)⟩⟩, .regular ⟨.polynomial 18,[99, 79, 84, 95, 97, 83, 33],⟨areaIndex (0,4,9),true,(376607/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[75, 96, 3, 84, 0, 7, 37],⟨areaIndex (0,4,7),true,(43419/250000)⟩⟩, .regular ⟨.polynomial 19,[93, 81, 3, 85, 1, 5, 72],⟨areaIndex (4,8,9),true,(7847/50000)⟩⟩,
   .regular ⟨.polynomial 40,[89, 77, 54, 85, 88, 20, 39],⟨areaIndex (2,4,7),true,(112123/1000000)⟩⟩, .regular ⟨.polynomial 20,[98, 1, 82, 3, 19, 78, 70],⟨areaIndex (0,7,8),true,(18209/125000)⟩⟩,
   .regular ⟨.polynomial 41,[105, 76, 100, 33, 39, 16, 38],⟨areaIndex (0,8,9),true,(219997/1000000)⟩⟩, .regular ⟨.polynomial 42,[76, 20, 41],⟨areaIndex (0,3,4),false,(743211/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(743211/1000000)⟩, ⟨areaIndex (0,8,9),true,(219997/1000000)⟩, ⟨areaIndex (0,7,8),true,(18209/125000)⟩,
   ⟨areaIndex (2,4,7),true,(112123/1000000)⟩, ⟨areaIndex (4,8,9),true,(7847/50000)⟩, ⟨areaIndex (0,4,7),true,(43419/250000)⟩,
   ⟨areaIndex (0,4,9),true,(376607/1000000)⟩, ⟨areaIndex (2,4,8),true,(157201/1000000)⟩, ⟨areaIndex (0,8,9),true,(53403/250000)⟩,
   ⟨areaIndex (0,7,9),true,(189199/1000000)⟩, ⟨areaIndex (3,5,8),true,(28529/200000)⟩, ⟨areaIndex (2,5,8),true,(26041/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 43,[101, 5, 89],⟨areaIndex (0,3,4),true,(89919/250000)⟩⟩, .regular ⟨.polynomial 21,[78, 13, 11],⟨areaIndex (0,3,8),false,(295671/500000)⟩⟩,
   .regular ⟨.polynomial 22,[103, 4, 87],⟨areaIndex (0,3,8),true,(41459/125000)⟩⟩, .regular ⟨.polynomial 23,[101, 15, 85],⟨areaIndex (0,4,5),true,(6643/20000)⟩⟩,
   .regular ⟨.polynomial 44,[20, 7, 93],⟨areaIndex (2,3,4),true,(4927/15625)⟩⟩, .regular ⟨.polynomial 45,[15, 48, 83],⟨areaIndex (3,8,9),false,(137873/250000)⟩⟩,
   .regular ⟨.polynomial 46,[91, 20, 38],⟨areaIndex (3,8,9),true,(340777/1000000)⟩⟩, .regular ⟨.polynomial 26,[89, 11, 85],⟨areaIndex (4,5,9),true,(17147/50000)⟩⟩,
   .regular ⟨.polynomial 47,[0],⟨areaIndex (3,4,9),false,(537197/1000000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (0,2,5),true,(6643/20000)⟩⟩,
   .regular ⟨.polynomial 48,[5],⟨areaIndex (2,4,5),false,(10698/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,3,9, true⟩,[88, 24, 42, 112, 26, 97],⟨areaIndex (3,7,9),true,(3607/31250)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(3607/31250)⟩, ⟨areaIndex (2,4,5),false,(10698/15625)⟩, ⟨areaIndex (0,2,5),true,(6643/20000)⟩,
   ⟨areaIndex (3,4,9),false,(537197/1000000)⟩, ⟨areaIndex (4,5,9),true,(17147/50000)⟩, ⟨areaIndex (3,8,9),true,(340777/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(137873/250000)⟩, ⟨areaIndex (2,3,4),true,(4927/15625)⟩, ⟨areaIndex (0,4,5),true,(6643/20000)⟩,
   ⟨areaIndex (0,3,8),true,(41459/125000)⟩, ⟨areaIndex (0,3,8),false,(295671/500000)⟩, ⟨areaIndex (0,3,4),true,(89919/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,5,9, true⟩,[89, 25, 43, 113, 107, 55],⟨areaIndex (5,7,9),false,(257507/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[90, 23, 25, 10, 117, 105, 71],⟨areaIndex (2,8,9),true,(104907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, false⟩,[12, 99, 16, 115, 14, 112],⟨areaIndex (0,4,7),false,(494817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[4, 97, 26, 22, 54, 96, 32],⟨areaIndex (7,8,9),true,(72941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,5, true⟩,[7, 97, 4, 105, 118, 12, 111],⟨areaIndex (0,5,7),true,(99929/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[8, 98, 5, 106, 14, 115, 18],⟨areaIndex (0,7,8),true,(9769/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[61, 35, 6, 31, 125, 8, 122],⟨areaIndex (0,2,7),true,(188551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[62, 97, 12, 29, 126, 9, 123],⟨areaIndex (0,2,8),true,(214039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[63, 98, 13, 30, 97, 35],⟨areaIndex (0,3,8),false,(570317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[64, 99, 14, 31, 123, 116],⟨areaIndex (0,5,8),true,(7367/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,3, true⟩,[16, 6, 10, 107, 1, 37],⟨areaIndex (0,3,7),false,(56033/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[17, 7, 11, 108, 33, 109],⟨areaIndex (3,5,7),true,(73443/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(73443/500000)⟩, ⟨areaIndex (0,3,7),false,(56033/200000)⟩, ⟨areaIndex (0,5,8),true,(7367/50000)⟩,
   ⟨areaIndex (0,3,8),false,(570317/1000000)⟩, ⟨areaIndex (0,2,8),true,(214039/1000000)⟩, ⟨areaIndex (0,2,7),true,(188551/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(9769/62500)⟩, ⟨areaIndex (0,5,7),true,(99929/250000)⟩, ⟨areaIndex (7,8,9),true,(72941/500000)⟩,
   ⟨areaIndex (0,4,7),false,(494817/1000000)⟩, ⟨areaIndex (2,8,9),true,(104907/1000000)⟩, ⟨areaIndex (5,7,9),false,(257507/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[18, 8, 12, 109, 114, 106, 16],⟨areaIndex (4,5,7),true,(33787/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,3, true⟩,[12, 9, 103, 105, 102, 2, 40],⟨areaIndex (0,3,8),false,(566693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[13, 10, 104, 106, 2, 112],⟨areaIndex (3,5,8),true,(30369/200000)⟩⟩, .regular ⟨.polynomial 31,[128, 9, 112],⟨areaIndex (0,3,8),true,(10697/31250)⟩⟩,
   .regular ⟨.polynomial 32,[126, 6, 110],⟨areaIndex (0,4,5),true,(16667/50000)⟩⟩, .regular ⟨.polynomial 3,[72, 2, 107],⟨areaIndex (3,8,9),false,(135573/250000)⟩⟩,
   .regular ⟨.polynomial 33,[115, 18, 14],⟨areaIndex (3,8,9),true,(177153/500000)⟩⟩, .regular ⟨.polynomial 34,[111, 109, 15],⟨areaIndex (5,7,9),true,(165941/500000)⟩⟩,
   .regular ⟨.polynomial 35,[139, 8, 133, 125, 109],⟨areaIndex (2,3,7),true,(113577/1000000)⟩⟩, .regular ⟨.polynomial 6,[134, 119, 48, 9, 110],⟨areaIndex (3,7,9),true,(58001/500000)⟩⟩,
   .regular ⟨.polynomial 7,[7, 0, 120, 119, 4],⟨areaIndex (3,5,7),true,(75749/500000)⟩⟩, .regular ⟨.polynomial 11,[137, 113, 130, 8, 78],⟨areaIndex (0,5,8),true,(30311/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(30311/200000)⟩, ⟨areaIndex (3,5,7),true,(75749/500000)⟩, ⟨areaIndex (3,7,9),true,(58001/500000)⟩,
   ⟨areaIndex (2,3,7),true,(113577/1000000)⟩, ⟨areaIndex (5,7,9),true,(165941/500000)⟩, ⟨areaIndex (3,8,9),true,(177153/500000)⟩,
   ⟨areaIndex (3,8,9),false,(135573/250000)⟩, ⟨areaIndex (0,4,5),true,(16667/50000)⟩, ⟨areaIndex (0,3,8),true,(10697/31250)⟩,
   ⟨areaIndex (3,5,8),true,(30369/200000)⟩, ⟨areaIndex (0,3,8),false,(566693/1000000)⟩, ⟨areaIndex (4,5,7),true,(33787/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[129, 114, 94, 9, 79],⟨areaIndex (2,5,8),true,(106031/1000000)⟩⟩, .regular ⟨.polynomial 12,[2, 115, 123, 117, 24],⟨areaIndex (3,5,8),true,(76339/500000)⟩⟩,
   .regular ⟨.polynomial 15,[124, 144, 96, 37, 130, 9, 78],⟨areaIndex (0,4,9),true,(759/2000)⟩⟩, .regular ⟨.polynomial 17,[125, 20, 97, 140, 131, 22, 79],⟨areaIndex (0,7,9),true,(12377/62500)⟩⟩,
   .regular ⟨.polynomial 37,[126, 20, 98, 12, 132, 4, 80],⟨areaIndex (0,8,9),true,(226337/1000000)⟩⟩, .regular ⟨.polynomial 38,[147, 3, 139, 134, 21, 131, 118],⟨areaIndex (2,4,8),true,(81517/500000)⟩⟩,
   .regular ⟨.polynomial 39,[123, 144, 2, 132, 3, 7, 85],⟨areaIndex (0,4,7),true,(89217/500000)⟩⟩, .regular ⟨.polynomial 19,[141, 129, 2, 133, 4, 5, 120],⟨areaIndex (4,8,9),true,(163079/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[137, 125, 102, 133, 136, 19, 87],⟨areaIndex (2,4,7),true,(28171/250000)⟩⟩, .regular ⟨.polynomial 41,[152, 123, 147, 31, 35, 14, 85],⟨areaIndex (0,8,9),true,(117373/500000)⟩⟩,
   .regular ⟨.polynomial 42,[123, 17, 88],⟨areaIndex (0,3,4),false,(366467/500000)⟩⟩, .regular ⟨.polynomial 43,[148, 4, 136],⟨areaIndex (0,3,4),true,(182217/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(182217/500000)⟩, ⟨areaIndex (0,3,4),false,(366467/500000)⟩, ⟨areaIndex (0,8,9),true,(117373/500000)⟩,
   ⟨areaIndex (2,4,7),true,(28171/250000)⟩, ⟨areaIndex (4,8,9),true,(163079/1000000)⟩, ⟨areaIndex (0,4,7),true,(89217/500000)⟩,
   ⟨areaIndex (2,4,8),true,(81517/500000)⟩, ⟨areaIndex (0,8,9),true,(226337/1000000)⟩, ⟨areaIndex (0,7,9),true,(12377/62500)⟩,
   ⟨areaIndex (0,4,9),true,(759/2000)⟩, ⟨areaIndex (3,5,8),true,(76339/500000)⟩, ⟨areaIndex (2,5,8),true,(106031/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 23,[146, 12, 130],⟨areaIndex (0,4,5),true,(67511/200000)⟩⟩, .regular ⟨.polynomial 24,[13, 31, 129],⟨areaIndex (0,5,7),true,(400859/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 5, 139],⟨areaIndex (2,3,4),true,(319261/1000000)⟩⟩, .regular ⟨.polynomial 45,[13, 94, 129],⟨areaIndex (3,8,9),false,(541459/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[137, 18, 36],⟨areaIndex (3,8,9),true,(88721/250000)⟩⟩, .regular ⟨.polynomial 26,[135, 9, 131],⟨areaIndex (4,5,9),true,(349079/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[0],⟨areaIndex (3,4,9),false,(265529/500000)⟩⟩, .support 49 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (1023/1000)⟩ [161, 40] ⟨areaIndex (0,2,7),true,(24959/125000)⟩,
   .regular ⟨.polynomial 29,[7],⟨areaIndex (0,2,5),true,(67511/200000)⟩⟩, .regular ⟨.polynomial 48,[6],⟨areaIndex (2,4,5),false,(680739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,3,9, true⟩,[135, 23, 8, 159, 73, 144],⟨areaIndex (3,7,9),true,(117341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,5,9, true⟩,[136, 24, 9, 160, 154, 102],⟨areaIndex (5,7,9),false,(506407/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(506407/1000000)⟩, ⟨areaIndex (3,7,9),true,(117341/1000000)⟩, ⟨areaIndex (2,4,5),false,(680739/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(67511/200000)⟩, ⟨areaIndex (0,2,7),true,(24959/125000)⟩, ⟨areaIndex (3,4,9),false,(265529/500000)⟩,
   ⟨areaIndex (4,5,9),true,(349079/1000000)⟩, ⟨areaIndex (3,8,9),true,(88721/250000)⟩, ⟨areaIndex (3,8,9),false,(541459/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(319261/1000000)⟩, ⟨areaIndex (0,5,7),true,(400859/1000000)⟩, ⟨areaIndex (0,4,5),true,(67511/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[137, 22, 24, 32, 164, 152, 118],⟨areaIndex (2,8,9),true,(105289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, false⟩,[35, 146, 43, 162, 14, 159],⟨areaIndex (0,4,7),false,(477109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[4, 144, 25, 20, 101, 143, 30],⟨areaIndex (7,8,9),true,(150667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[8, 144, 4, 152, 35, 161, 17],⟨areaIndex (0,7,8),true,(161481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[107, 142, 11, 26, 171, 7, 168],⟨areaIndex (0,2,8),true,(110381/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[108, 143, 12, 27, 142, 80],⟨areaIndex (0,3,8),false,(1737/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[109, 144, 13, 28, 168, 161],⟨areaIndex (0,5,8),true,(2374/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[15, 4, 8, 152, 29, 153],⟨areaIndex (3,5,7),true,(152287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[16, 5, 9, 153, 158, 150, 14],⟨areaIndex (4,5,7),true,(136983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 6, 147, 149, 1, 155],⟨areaIndex (3,5,8),true,(155417/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[171, 6, 155],⟨areaIndex (0,3,8),true,(347481/1000000)⟩⟩, .regular ⟨.polynomial 32,[169, 4, 153],⟨areaIndex (0,4,5),true,(21121/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(21121/62500)⟩, ⟨areaIndex (0,3,8),true,(347481/1000000)⟩, ⟨areaIndex (3,5,8),true,(155417/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(136983/1000000)⟩, ⟨areaIndex (3,5,7),true,(152287/1000000)⟩, ⟨areaIndex (0,5,8),true,(2374/15625)⟩,
   ⟨areaIndex (0,3,8),false,(1737/3125)⟩, ⟨areaIndex (0,2,8),true,(110381/500000)⟩, ⟨areaIndex (0,7,8),true,(161481/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(150667/1000000)⟩, ⟨areaIndex (0,4,7),false,(477109/1000000)⟩, ⟨areaIndex (2,8,9),true,(105289/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 50,[5, 8, 152],⟨areaIndex (0,5,7),true,(406417/1000000)⟩⟩, .regular ⟨.polynomial 3,[116, 3, 151],⟨areaIndex (3,8,9),false,(3367/6250)⟩⟩,
   .regular ⟨.polynomial 33,[159, 15, 11],⟨areaIndex (3,8,9),true,(22563/62500)⟩⟩, .regular ⟨.polynomial 34,[155, 153, 12],⟨areaIndex (5,7,9),true,(336667/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[183, 8, 177, 169, 153],⟨areaIndex (2,3,7),true,(115057/1000000)⟩⟩, .regular ⟨.polynomial 6,[178, 163, 92, 9, 154],⟨areaIndex (3,7,9),true,(117571/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 0, 164, 163, 4],⟨areaIndex (3,5,7),true,(38431/250000)⟩⟩, .regular ⟨.polynomial 11,[181, 157, 174, 9, 122],⟨areaIndex (0,5,8),true,(153191/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[173, 158, 138, 10, 123],⟨areaIndex (2,5,8),true,(106597/1000000)⟩⟩, .regular ⟨.polynomial 12,[2, 159, 167, 161, 21],⟨areaIndex (3,5,8),true,(155681/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[168, 188, 140, 34, 174, 10, 122],⟨areaIndex (0,4,9),true,(609/1600)⟩⟩, .regular ⟨.polynomial 17,[169, 27, 141, 184, 175, 10, 123],⟨areaIndex (0,7,9),true,(207229/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(207229/1000000)⟩, ⟨areaIndex (0,4,9),true,(609/1600)⟩, ⟨areaIndex (3,5,8),true,(155681/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(106597/1000000)⟩, ⟨areaIndex (0,5,8),true,(153191/1000000)⟩, ⟨areaIndex (3,5,7),true,(38431/250000)⟩,
   ⟨areaIndex (3,7,9),true,(117571/1000000)⟩, ⟨areaIndex (2,3,7),true,(115057/1000000)⟩, ⟨areaIndex (5,7,9),true,(336667/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(22563/62500)⟩, ⟨areaIndex (3,8,9),false,(3367/6250)⟩, ⟨areaIndex (0,5,7),true,(406417/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 38,[190, 2, 182, 177, 19, 174, 161],⟨areaIndex (2,4,8),true,(20633/125000)⟩⟩, .regular ⟨.polynomial 39,[166, 187, 1, 175, 2, 6, 128],⟨areaIndex (0,4,7),true,(90407/500000)⟩⟩,
   .regular ⟨.polynomial 19,[184, 172, 40, 176, 3, 4, 163],⟨areaIndex (4,8,9),true,(82731/500000)⟩⟩, .regular ⟨.polynomial 40,[180, 168, 145, 176, 179, 18, 130],⟨areaIndex (2,4,7),true,(112901/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[195, 166, 190, 27, 31, 13, 128],⟨areaIndex (0,8,9),true,(59911/250000)⟩⟩, .regular ⟨.polynomial 42,[166, 17, 131],⟨areaIndex (0,3,4),false,(364169/500000)⟩⟩,
   .regular ⟨.polynomial 43,[191, 4, 179],⟨areaIndex (0,3,4),true,(183407/500000)⟩⟩, .regular ⟨.polynomial 23,[189, 11, 173],⟨areaIndex (0,4,5),true,(339191/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 28, 172],⟨areaIndex (0,5,7),true,(50959/125000)⟩⟩, .regular ⟨.polynomial 44,[16, 5, 182],⟨areaIndex (2,3,4),true,(160479/500000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 137, 172],⟨areaIndex (3,8,9),false,(67307/125000)⟩⟩, .regular ⟨.polynomial 46,[180, 17, 32],⟨areaIndex (3,8,9),true,(180619/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(180619/500000)⟩, ⟨areaIndex (3,8,9),false,(67307/125000)⟩, ⟨areaIndex (2,3,4),true,(160479/500000)⟩,
   ⟨areaIndex (0,5,7),true,(50959/125000)⟩, ⟨areaIndex (0,4,5),true,(339191/1000000)⟩, ⟨areaIndex (0,3,4),true,(183407/500000)⟩,
   ⟨areaIndex (0,3,4),false,(364169/500000)⟩, ⟨areaIndex (0,8,9),true,(59911/250000)⟩, ⟨areaIndex (2,4,7),true,(112901/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(82731/500000)⟩, ⟨areaIndex (0,4,7),true,(90407/500000)⟩, ⟨areaIndex (2,4,8),true,(20633/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 26,[178, 9, 174],⟨areaIndex (4,5,9),true,(175731/500000)⟩⟩, .regular ⟨.polynomial 47,[0],⟨areaIndex (3,4,9),false,(21147/40000)⟩⟩,
   .support 49 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (1023/1000)⟩ [204, 36] ⟨areaIndex (0,2,7),true,(103183/500000)⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (0,2,5),true,(339191/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[6],⟨areaIndex (2,4,5),false,(339521/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,3,9, true⟩,[178, 22, 8, 202, 116, 187],⟨areaIndex (3,7,9),true,(29497/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,5,9, true⟩,[179, 23, 9, 203, 197, 145],⟨areaIndex (5,7,9),false,(100701/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[180, 21, 23, 32, 207, 195, 161],⟨areaIndex (2,8,9),true,(52737/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, false⟩,[38, 189, 40, 205, 14, 202],⟨areaIndex (0,4,7),false,(93811/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[4, 187, 24, 20, 144, 186, 29],⟨areaIndex (7,8,9),true,(9543/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[8, 187, 4, 195, 35, 204, 17],⟨areaIndex (0,7,8),true,(81781/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[150, 185, 11, 25, 214, 7, 211],⟨areaIndex (0,2,8),true,(223487/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(223487/1000000)⟩, ⟨areaIndex (0,7,8),true,(81781/500000)⟩, ⟨areaIndex (7,8,9),true,(9543/62500)⟩,
   ⟨areaIndex (0,4,7),false,(93811/200000)⟩, ⟨areaIndex (2,8,9),true,(52737/500000)⟩, ⟨areaIndex (5,7,9),false,(100701/200000)⟩,
   ⟨areaIndex (3,7,9),true,(29497/250000)⟩, ⟨areaIndex (2,4,5),false,(339521/500000)⟩, ⟨areaIndex (0,2,5),true,(339191/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(103183/500000)⟩, ⟨areaIndex (3,4,9),false,(21147/40000)⟩, ⟨areaIndex (4,5,9),true,(175731/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[151, 186, 12, 26, 185, 123],⟨areaIndex (0,3,8),false,(275753/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[152, 187, 13, 27, 211, 204],⟨areaIndex (0,5,8),true,(4791/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[15, 4, 8, 195, 28, 196],⟨areaIndex (3,5,7),true,(76989/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[16, 5, 9, 196, 201, 193, 14],⟨areaIndex (4,5,7),true,(3441/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 6, 190, 192, 1, 198],⟨areaIndex (3,5,8),true,(1253/8000)⟩⟩, .regular ⟨.polynomial 31,[214, 6, 198],⟨areaIndex (0,3,8),true,(174781/500000)⟩⟩,
   .regular ⟨.polynomial 32,[212, 4, 196],⟨areaIndex (0,4,5),true,(21207/62500)⟩⟩, .regular ⟨.polynomial 50,[5, 8, 195],⟨areaIndex (0,5,7),true,(204937/500000)⟩⟩,
   .regular ⟨.polynomial 3,[159, 3, 194],⟨areaIndex (3,8,9),false,(67189/125000)⟩⟩, .regular ⟨.polynomial 33,[202, 15, 11],⟨areaIndex (3,8,9),true,(90919/250000)⟩⟩,
   .regular ⟨.polynomial 34,[198, 196, 12],⟨areaIndex (5,7,9),true,(5292/15625)⟩⟩, .regular ⟨.polynomial 35,[226, 8, 220, 212, 196],⟨areaIndex (2,3,7),true,(361/3125)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(361/3125)⟩, ⟨areaIndex (5,7,9),true,(5292/15625)⟩, ⟨areaIndex (3,8,9),true,(90919/250000)⟩,
   ⟨areaIndex (3,8,9),false,(67189/125000)⟩, ⟨areaIndex (0,5,7),true,(204937/500000)⟩, ⟨areaIndex (0,4,5),true,(21207/62500)⟩,
   ⟨areaIndex (0,3,8),true,(174781/500000)⟩, ⟨areaIndex (3,5,8),true,(1253/8000)⟩, ⟨areaIndex (4,5,7),true,(3441/25000)⟩,
   ⟨areaIndex (3,5,7),true,(76989/500000)⟩, ⟨areaIndex (0,5,8),true,(4791/31250)⟩, ⟨areaIndex (0,3,8),false,(275753/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 6,[221, 206, 135, 9, 197],⟨areaIndex (3,7,9),true,(59031/500000)⟩⟩, .regular ⟨.polynomial 7,[8, 0, 207, 206, 4],⟨areaIndex (3,5,7),true,(154477/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[224, 200, 217, 9, 165],⟨areaIndex (0,5,8),true,(9609/62500)⟩⟩, .regular ⟨.polynomial 36,[216, 201, 181, 10, 166],⟨areaIndex (2,5,8),true,(26697/250000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 202, 210, 204, 21],⟨areaIndex (3,5,8),true,(78359/500000)⟩⟩, .regular ⟨.polynomial 15,[211, 231, 183, 34, 217, 10, 165],⟨areaIndex (0,4,9),true,(381093/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[212, 27, 184, 227, 218, 10, 166],⟨areaIndex (0,7,9),true,(42541/200000)⟩⟩, .regular ⟨.polynomial 38,[233, 2, 225, 220, 19, 217, 204],⟨areaIndex (2,4,8),true,(10363/62500)⟩⟩,
   .regular ⟨.polynomial 39,[209, 230, 1, 218, 2, 6, 171],⟨areaIndex (0,4,7),true,(181917/1000000)⟩⟩, .regular ⟨.polynomial 19,[227, 215, 40, 219, 3, 4, 206],⟨areaIndex (4,8,9),true,(166511/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[223, 211, 188, 219, 222, 18, 173],⟨areaIndex (2,4,7),true,(112979/1000000)⟩⟩, .regular ⟨.polynomial 41,[238, 209, 233, 27, 31, 13, 171],⟨areaIndex (0,8,9),true,(48287/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(48287/200000)⟩, ⟨areaIndex (2,4,7),true,(112979/1000000)⟩, ⟨areaIndex (4,8,9),true,(166511/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(181917/1000000)⟩, ⟨areaIndex (2,4,8),true,(10363/62500)⟩, ⟨areaIndex (0,7,9),true,(42541/200000)⟩,
   ⟨areaIndex (0,4,9),true,(381093/1000000)⟩, ⟨areaIndex (3,5,8),true,(78359/500000)⟩, ⟨areaIndex (2,5,8),true,(26697/250000)⟩,
   ⟨areaIndex (0,5,8),true,(9609/62500)⟩, ⟨areaIndex (3,5,7),true,(154477/1000000)⟩, ⟨areaIndex (3,7,9),true,(59031/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 42,[209, 17, 174],⟨areaIndex (0,3,4),false,(363481/500000)⟩⟩, .regular ⟨.polynomial 43,[234, 4, 222],⟨areaIndex (0,3,4),true,(367917/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[211, 235, 12],⟨areaIndex (0,5,7),false,(31633/50000)⟩⟩, .regular ⟨.polynomial 23,[233, 12, 217],⟨areaIndex (0,4,5),true,(10617/31250)⟩⟩,
   .regular ⟨.polynomial 24,[13, 29, 216],⟨areaIndex (0,5,7),true,(205153/500000)⟩⟩, .regular ⟨.polynomial 44,[17, 6, 226],⟨areaIndex (2,3,4),true,(321499/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 181, 216],⟨areaIndex (3,8,9),false,(537419/1000000)⟩⟩, .regular ⟨.polynomial 46,[224, 18, 33],⟨areaIndex (3,8,9),true,(291/800)⟩⟩,
   .regular ⟨.polynomial 26,[222, 10, 218],⟨areaIndex (4,5,9),true,(352511/1000000)⟩⟩, .regular ⟨.polynomial 47,[0],⟨areaIndex (3,4,9),false,(263813/500000)⟩⟩,
   .support 49 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (1023/1000)⟩ [248, 37] ⟨areaIndex (0,2,7),true,(209411/1000000)⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (0,2,5),true,(10617/31250)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(10617/31250)⟩, ⟨areaIndex (0,2,7),true,(209411/1000000)⟩, ⟨areaIndex (3,4,9),false,(263813/500000)⟩,
   ⟨areaIndex (4,5,9),true,(352511/1000000)⟩, ⟨areaIndex (3,8,9),true,(291/800)⟩, ⟨areaIndex (3,8,9),false,(537419/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(321499/1000000)⟩, ⟨areaIndex (0,5,7),true,(205153/500000)⟩, ⟨areaIndex (0,4,5),true,(10617/31250)⟩,
   ⟨areaIndex (0,5,7),false,(31633/50000)⟩, ⟨areaIndex (0,3,4),true,(367917/1000000)⟩, ⟨areaIndex (0,3,4),false,(363481/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 48,[6],⟨areaIndex (2,4,5),false,(678501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,3,9, true⟩,[222, 23, 8, 246, 160, 231],⟨areaIndex (3,7,9),true,(118207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,5,9, true⟩,[223, 24, 9, 247, 241, 189],⟨areaIndex (5,7,9),false,(502523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[224, 22, 24, 33, 251, 239, 205],⟨areaIndex (2,8,9),true,(105549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, false⟩,[39, 233, 41, 249, 15, 246],⟨areaIndex (0,4,7),false,(233053/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,5,9, true⟩,[14, 229, 42, 26, 244, 2],⟨areaIndex (5,8,9),false,(245731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[5, 232, 26, 22, 189, 231, 31],⟨areaIndex (7,8,9),true,(153497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[9, 232, 5, 240, 37, 249, 19],⟨areaIndex (0,7,8),true,(32877/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[195, 230, 12, 27, 259, 8, 256],⟨areaIndex (0,2,8),true,(14033/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[196, 231, 13, 28, 230, 168],⟨areaIndex (0,3,8),false,(55001/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[197, 232, 14, 29, 256, 249],⟨areaIndex (0,5,8),true,(153787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[16, 4, 9, 240, 30, 241],⟨areaIndex (3,5,7),true,(77283/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(77283/500000)⟩, ⟨areaIndex (0,5,8),true,(153787/1000000)⟩, ⟨areaIndex (0,3,8),false,(55001/100000)⟩,
   ⟨areaIndex (0,2,8),true,(14033/62500)⟩, ⟨areaIndex (0,7,8),true,(32877/200000)⟩, ⟨areaIndex (7,8,9),true,(153497/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(245731/1000000)⟩, ⟨areaIndex (0,4,7),false,(233053/500000)⟩, ⟨areaIndex (2,8,9),true,(105549/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(502523/1000000)⟩, ⟨areaIndex (3,7,9),true,(118207/1000000)⟩, ⟨areaIndex (2,4,5),false,(678501/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[17, 5, 10, 241, 246, 238, 15],⟨areaIndex (4,5,7),true,(34477/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[10, 6, 235, 237, 1, 243],⟨areaIndex (3,5,8),true,(1963/12500)⟩⟩,
   .regular ⟨.polynomial 31,[259, 6, 243],⟨areaIndex (0,3,8),true,(70077/200000)⟩⟩, .regular ⟨.polynomial 32,[257, 4, 241],⟨areaIndex (0,4,5),true,(339787/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 8, 240],⟨areaIndex (0,5,7),true,(102793/250000)⟩⟩, .regular ⟨.polynomial 3,[204, 3, 239],⟨areaIndex (3,8,9),false,(537097/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[247, 16, 11],⟨areaIndex (3,8,9),true,(11397/31250)⟩⟩, .regular ⟨.polynomial 34,[243, 241, 12],⟨areaIndex (5,7,9),true,(339497/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[271, 8, 265, 257, 241],⟨areaIndex (2,3,7),true,(115681/1000000)⟩⟩, .regular ⟨.polynomial 6,[266, 251, 180, 9, 242],⟨areaIndex (3,7,9),true,(118233/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 0, 252, 251, 4],⟨areaIndex (3,5,7),true,(154737/1000000)⟩⟩, .regular ⟨.polynomial 11,[269, 245, 262, 9, 210],⟨areaIndex (0,5,8),true,(76967/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(76967/500000)⟩, ⟨areaIndex (3,5,7),true,(154737/1000000)⟩, ⟨areaIndex (3,7,9),true,(118233/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(115681/1000000)⟩, ⟨areaIndex (5,7,9),true,(339497/1000000)⟩, ⟨areaIndex (3,8,9),true,(11397/31250)⟩,
   ⟨areaIndex (3,8,9),false,(537097/1000000)⟩, ⟨areaIndex (0,5,7),true,(102793/250000)⟩, ⟨areaIndex (0,4,5),true,(339787/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(70077/200000)⟩, ⟨areaIndex (3,5,8),true,(1963/12500)⟩, ⟨areaIndex (4,5,7),true,(34477/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 36,[261, 246, 226, 10, 211],⟨areaIndex (2,5,8),true,(53427/500000)⟩⟩, .regular ⟨.polynomial 12,[2, 247, 255, 249, 22],⟨areaIndex (3,5,8),true,(9817/62500)⟩⟩,
   .regular ⟨.polynomial 15,[256, 276, 228, 36, 262, 10, 210],⟨areaIndex (0,4,9),true,(190647/500000)⟩⟩, .regular ⟨.polynomial 17,[257, 28, 229, 272, 263, 10, 211],⟨areaIndex (0,7,9),true,(3362/15625)⟩⟩,
   .regular ⟨.polynomial 38,[278, 2, 270, 265, 19, 262, 249],⟨areaIndex (2,4,8),true,(166073/1000000)⟩⟩, .regular ⟨.polynomial 39,[254, 275, 1, 263, 2, 6, 216],⟨areaIndex (0,4,7),true,(182373/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[272, 260, 42, 264, 3, 4, 251],⟨areaIndex (4,8,9),true,(16689/100000)⟩⟩, .regular ⟨.polynomial 40,[268, 256, 233, 264, 267, 18, 218],⟨areaIndex (2,4,7),true,(11301/100000)⟩⟩,
   .regular ⟨.polynomial 41,[283, 254, 278, 28, 32, 13, 216],⟨areaIndex (0,8,9),true,(242099/1000000)⟩⟩, .regular ⟨.polynomial 42,[254, 17, 219],⟨areaIndex (0,3,4),false,(726487/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[279, 4, 267],⟨areaIndex (0,3,4),true,(368373/1000000)⟩⟩, .regular ⟨.polynomial 51,[256, 280, 12],⟨areaIndex (0,5,7),false,(1581/2500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(1581/2500)⟩, ⟨areaIndex (0,3,4),true,(368373/1000000)⟩, ⟨areaIndex (0,3,4),false,(726487/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(242099/1000000)⟩, ⟨areaIndex (2,4,7),true,(11301/100000)⟩, ⟨areaIndex (4,8,9),true,(16689/100000)⟩,
   ⟨areaIndex (0,4,7),true,(182373/1000000)⟩, ⟨areaIndex (2,4,8),true,(166073/1000000)⟩, ⟨areaIndex (0,7,9),true,(3362/15625)⟩,
   ⟨areaIndex (0,4,9),true,(190647/500000)⟩, ⟨areaIndex (3,5,8),true,(9817/62500)⟩, ⟨areaIndex (2,5,8),true,(53427/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 23,[278, 12, 262],⟨areaIndex (0,4,5),true,(169967/500000)⟩⟩, .regular ⟨.polynomial 24,[13, 29, 261],⟨areaIndex (0,5,7),true,(411319/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 6, 271],⟨areaIndex (2,3,4),true,(321691/1000000)⟩⟩, .regular ⟨.polynomial 45,[13, 226, 261],⟨areaIndex (3,8,9),false,(107413/200000)⟩⟩,
   .regular ⟨.polynomial 46,[269, 18, 33],⟨areaIndex (3,8,9),true,(36473/100000)⟩⟩, .regular ⟨.polynomial 26,[267, 10, 263],⟨areaIndex (4,5,9),true,(35289/100000)⟩⟩,
   .regular ⟨.polynomial 47,[0],⟨areaIndex (3,4,9),false,(527247/1000000)⟩⟩, .support 49 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (1023/1000)⟩ [293, 38] ⟨areaIndex (0,2,7),true,(105263/500000)⟩,
   .regular ⟨.polynomial 29,[7],⟨areaIndex (0,2,5),true,(169967/500000)⟩⟩, .regular ⟨.polynomial 48,[6],⟨areaIndex (2,4,5),false,(678309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,3,9, true⟩,[267, 23, 8, 291, 205, 276],⟨areaIndex (3,7,9),true,(59141/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[268, 21, 23, 32, 295, 283, 249],⟨areaIndex (2,8,9),true,(105579/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(105579/1000000)⟩, ⟨areaIndex (3,7,9),true,(59141/500000)⟩, ⟨areaIndex (2,4,5),false,(678309/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(169967/500000)⟩, ⟨areaIndex (0,2,7),true,(105263/500000)⟩, ⟨areaIndex (3,4,9),false,(527247/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(35289/100000)⟩, ⟨areaIndex (3,8,9),true,(36473/100000)⟩, ⟨areaIndex (3,8,9),false,(107413/200000)⟩,
   ⟨areaIndex (2,3,4),true,(321691/1000000)⟩, ⟨areaIndex (0,5,7),true,(411319/1000000)⟩, ⟨areaIndex (0,4,5),true,(169967/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,0,4, false⟩,[38, 277, 40, 293, 14, 290],⟨areaIndex (0,4,7),false,(232541/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,5,9, true⟩,[39, 278, 41, 294, 288, 236, 43],⟨areaIndex (5,7,9),false,(501527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,5,9, true⟩,[14, 274, 42, 26, 289, 0],⟨areaIndex (5,8,9),false,(244381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[5, 277, 26, 22, 234, 276, 31],⟨areaIndex (7,8,9),true,(9613/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[9, 277, 5, 285, 37, 294, 19],⟨areaIndex (0,7,8),true,(82349/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[240, 275, 12, 27, 304, 8, 301],⟨areaIndex (0,2,8),true,(56231/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[241, 276, 13, 28, 275, 213],⟨areaIndex (0,3,8),false,(549499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[242, 277, 14, 29, 301, 294],⟨areaIndex (0,5,8),true,(153949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[16, 4, 9, 285, 30, 286],⟨areaIndex (3,5,7),true,(9673/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[17, 5, 10, 286, 291, 283, 15],⟨areaIndex (4,5,7),true,(138003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[8, 6, 280, 282, 1, 288],⟨areaIndex (3,5,8),true,(15739/100000)⟩⟩, .regular ⟨.polynomial 31,[304, 6, 288],⟨areaIndex (0,3,8),true,(175349/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(175349/500000)⟩, ⟨areaIndex (3,5,8),true,(15739/100000)⟩, ⟨areaIndex (4,5,7),true,(138003/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(9673/62500)⟩, ⟨areaIndex (0,5,8),true,(153949/1000000)⟩, ⟨areaIndex (0,3,8),false,(549499/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(56231/250000)⟩, ⟨areaIndex (0,7,8),true,(82349/500000)⟩, ⟨areaIndex (7,8,9),true,(9613/62500)⟩,
   ⟨areaIndex (5,8,9),false,(244381/1000000)⟩, ⟨areaIndex (5,7,9),false,(501527/1000000)⟩, ⟨areaIndex (0,4,7),false,(232541/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 32,[302, 4, 286],⟨areaIndex (0,4,5),true,(339949/1000000)⟩⟩, .regular ⟨.polynomial 50,[5, 8, 285],⟨areaIndex (0,5,7),true,(411647/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[249, 3, 284],⟨areaIndex (3,8,9),false,(536747/1000000)⟩⟩, .regular ⟨.polynomial 33,[292, 16, 11],⟨areaIndex (3,8,9),true,(36509/100000)⟩⟩,
   .regular ⟨.polynomial 34,[288, 286, 12],⟨areaIndex (5,7,9),true,(10619/31250)⟩⟩, .regular ⟨.polynomial 35,[316, 8, 310, 302, 286],⟨areaIndex (2,3,7),true,(115737/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[311, 296, 225, 9, 287],⟨areaIndex (3,7,9),true,(118291/1000000)⟩⟩, .regular ⟨.polynomial 7,[8, 0, 297, 296, 4],⟨areaIndex (3,5,7),true,(38733/250000)⟩⟩,
   .regular ⟨.polynomial 11,[314, 290, 307, 9, 255],⟨areaIndex (0,5,8),true,(30819/200000)⟩⟩, .regular ⟨.polynomial 36,[306, 291, 271, 10, 256],⟨areaIndex (2,5,8),true,(106909/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 292, 300, 294, 20],⟨areaIndex (3,5,8),true,(7871/50000)⟩⟩, .regular ⟨.polynomial 15,[301, 321, 273, 36, 307, 10, 255],⟨areaIndex (0,4,9),true,(381373/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(381373/1000000)⟩, ⟨areaIndex (3,5,8),true,(7871/50000)⟩, ⟨areaIndex (2,5,8),true,(106909/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(30819/200000)⟩, ⟨areaIndex (3,5,7),true,(38733/250000)⟩, ⟨areaIndex (3,7,9),true,(118291/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(115737/1000000)⟩, ⟨areaIndex (5,7,9),true,(10619/31250)⟩, ⟨areaIndex (3,8,9),true,(36509/100000)⟩,
   ⟨areaIndex (3,8,9),false,(536747/1000000)⟩, ⟨areaIndex (0,5,7),true,(411647/1000000)⟩, ⟨areaIndex (0,4,5),true,(339949/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 17,[302, 28, 274, 317, 308, 10, 256],⟨areaIndex (0,7,9),true,(21607/100000)⟩⟩, .regular ⟨.polynomial 38,[323, 2, 315, 310, 19, 307, 294],⟨areaIndex (2,4,8),true,(41567/250000)⟩⟩,
   .regular ⟨.polynomial 39,[299, 320, 1, 308, 2, 6, 261],⟨areaIndex (0,4,7),true,(18259/100000)⟩⟩, .regular ⟨.polynomial 19,[317, 305, 42, 309, 3, 4, 296],⟨areaIndex (4,8,9),true,(1337/8000)⟩⟩,
   .regular ⟨.polynomial 40,[313, 301, 278, 309, 312, 18, 263],⟨areaIndex (2,4,7),true,(56511/500000)⟩⟩, .regular ⟨.polynomial 41,[328, 299, 323, 29, 32, 13, 261],⟨areaIndex (0,8,9),true,(242343/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[323, 3, 311],⟨areaIndex (0,3,4),true,(36859/100000)⟩⟩, .regular ⟨.polynomial 51,[300, 324, 11],⟨areaIndex (0,5,7),false,(126441/200000)⟩⟩,
   .regular ⟨.polynomial 23,[322, 11, 306],⟨areaIndex (0,4,5),true,(68019/200000)⟩⟩, .regular ⟨.polynomial 24,[12, 28, 305],⟨areaIndex (0,5,7),true,(411793/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 5, 315],⟨areaIndex (2,3,4),true,(321759/1000000)⟩⟩, .regular ⟨.polynomial 45,[12, 270, 305],⟨areaIndex (3,8,9),false,(536717/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(536717/1000000)⟩, ⟨areaIndex (2,3,4),true,(321759/1000000)⟩, ⟨areaIndex (0,5,7),true,(411793/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(68019/200000)⟩, ⟨areaIndex (0,5,7),false,(126441/200000)⟩, ⟨areaIndex (0,3,4),true,(36859/100000)⟩,
   ⟨areaIndex (0,8,9),true,(242343/1000000)⟩, ⟨areaIndex (2,4,7),true,(56511/500000)⟩, ⟨areaIndex (4,8,9),true,(1337/8000)⟩,
   ⟨areaIndex (0,4,7),true,(18259/100000)⟩, ⟨areaIndex (2,4,8),true,(41567/250000)⟩, ⟨areaIndex (0,7,9),true,(21607/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 46,[313, 17, 32],⟨areaIndex (3,8,9),true,(365099/1000000)⟩⟩, .regular ⟨.polynomial 26,[311, 9, 307],⟨areaIndex (4,5,9),true,(113/320)⟩⟩,
   .regular ⟨.polynomial 47,[0],⟨areaIndex (3,4,9),false,(131753/250000)⟩⟩, .support 49 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (1023/1000)⟩ [337, 38] ⟨areaIndex (0,2,7),true,(210913/1000000)⟩,
   .regular ⟨.polynomial 29,[7],⟨areaIndex (0,2,5),true,(68019/200000)⟩⟩, .regular ⟨.polynomial 48,[6],⟨areaIndex (2,4,5),false,(678241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,3,9, true⟩,[311, 22, 8, 335, 249, 320],⟨areaIndex (3,7,9),true,(118339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[312, 20, 22, 31, 339, 327, 293],⟨areaIndex (2,8,9),true,(10559/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,5,9, true⟩,[37, 321, 39, 337, 331, 279, 41],⟨areaIndex (5,7,9),false,(501033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,5,9, true⟩,[13, 317, 40, 24, 332, 0],⟨areaIndex (5,8,9),false,(3047/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[4, 320, 24, 20, 277, 319, 29],⟨areaIndex (7,8,9),true,(153961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[8, 320, 4, 328, 35, 337, 17],⟨areaIndex (0,7,8),true,(164829/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(164829/1000000)⟩, ⟨areaIndex (7,8,9),true,(153961/1000000)⟩, ⟨areaIndex (5,8,9),false,(3047/12500)⟩,
   ⟨areaIndex (5,7,9),false,(501033/1000000)⟩, ⟨areaIndex (2,8,9),true,(10559/100000)⟩, ⟨areaIndex (3,7,9),true,(118339/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(678241/1000000)⟩, ⟨areaIndex (0,2,5),true,(68019/200000)⟩, ⟨areaIndex (0,2,7),true,(210913/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(131753/250000)⟩, ⟨areaIndex (4,5,9),true,(113/320)⟩, ⟨areaIndex (3,8,9),true,(365099/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[283, 318, 11, 25, 347, 7, 344],⟨areaIndex (0,2,8),true,(112557/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[284, 319, 12, 26, 318, 256],⟨areaIndex (0,3,8),false,(548997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[285, 320, 13, 27, 344, 337],⟨areaIndex (0,5,8),true,(154109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[15, 4, 8, 328, 28, 329],⟨areaIndex (3,5,7),true,(77481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[16, 5, 9, 329, 334, 326, 14],⟨areaIndex (4,5,7),true,(138073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[8, 6, 323, 325, 1, 331],⟨areaIndex (3,5,8),true,(157581/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[347, 6, 331],⟨areaIndex (0,3,8),true,(350829/1000000)⟩⟩, .regular ⟨.polynomial 32,[345, 4, 329],⟨areaIndex (0,4,5),true,(340109/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 8, 328],⟨areaIndex (0,5,7),true,(205969/500000)⟩⟩, .regular ⟨.polynomial 3,[292, 3, 327],⟨areaIndex (3,8,9),false,(134139/250000)⟩⟩,
   .regular ⟨.polynomial 33,[335, 15, 11],⟨areaIndex (3,8,9),true,(3653/10000)⟩⟩, .regular ⟨.polynomial 34,[331, 329, 12],⟨areaIndex (5,7,9),true,(339961/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(339961/1000000)⟩, ⟨areaIndex (3,8,9),true,(3653/10000)⟩, ⟨areaIndex (3,8,9),false,(134139/250000)⟩,
   ⟨areaIndex (0,5,7),true,(205969/500000)⟩, ⟨areaIndex (0,4,5),true,(340109/1000000)⟩, ⟨areaIndex (0,3,8),true,(350829/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(157581/1000000)⟩, ⟨areaIndex (4,5,7),true,(138073/1000000)⟩, ⟨areaIndex (3,5,7),true,(77481/500000)⟩,
   ⟨areaIndex (0,5,8),true,(154109/1000000)⟩, ⟨areaIndex (0,3,8),false,(548997/1000000)⟩, ⟨areaIndex (0,2,8),true,(112557/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 35,[359, 8, 353, 345, 329],⟨areaIndex (2,3,7),true,(11579/100000)⟩⟩, .regular ⟨.polynomial 6,[354, 339, 268, 9, 330],⟨areaIndex (3,7,9),true,(29587/250000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 0, 340, 339, 4],⟨areaIndex (3,5,7),true,(77523/500000)⟩⟩, .regular ⟨.polynomial 11,[357, 333, 350, 9, 298],⟨areaIndex (0,5,8),true,(77091/500000)⟩⟩,
   .regular ⟨.polynomial 36,[349, 334, 314, 10, 299],⟨areaIndex (2,5,8),true,(106939/1000000)⟩⟩, .regular ⟨.polynomial 12,[2, 335, 343, 337, 20],⟨areaIndex (3,5,8),true,(39399/250000)⟩⟩,
   .regular ⟨.polynomial 15,[344, 364, 316, 35, 350, 10, 298],⟨areaIndex (0,4,9),true,(381419/1000000)⟩⟩, .regular ⟨.polynomial 17,[345, 27, 317, 360, 351, 10, 299],⟨areaIndex (0,7,9),true,(54099/250000)⟩⟩,
   .regular ⟨.polynomial 38,[366, 2, 358, 353, 19, 350, 337],⟨areaIndex (2,4,8),true,(83183/500000)⟩⟩, .regular ⟨.polynomial 39,[342, 363, 1, 351, 2, 6, 304],⟨areaIndex (0,4,7),true,(45673/250000)⟩⟩,
   .regular ⟨.polynomial 19,[360, 348, 40, 352, 3, 4, 339],⟨areaIndex (4,8,9),true,(33447/200000)⟩⟩, .regular ⟨.polynomial 40,[356, 344, 321, 352, 355, 18, 306],⟨areaIndex (2,4,7),true,(11303/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(11303/100000)⟩, ⟨areaIndex (4,8,9),true,(33447/200000)⟩, ⟨areaIndex (0,4,7),true,(45673/250000)⟩,
   ⟨areaIndex (2,4,8),true,(83183/500000)⟩, ⟨areaIndex (0,7,9),true,(54099/250000)⟩, ⟨areaIndex (0,4,9),true,(381419/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(39399/250000)⟩, ⟨areaIndex (2,5,8),true,(106939/1000000)⟩, ⟨areaIndex (0,5,8),true,(77091/500000)⟩,
   ⟨areaIndex (3,5,7),true,(77523/500000)⟩, ⟨areaIndex (3,7,9),true,(29587/250000)⟩, ⟨areaIndex (2,3,7),true,(11579/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 41,[371, 342, 366, 28, 31, 13, 304],⟨areaIndex (0,8,9),true,(48499/200000)⟩⟩, .regular ⟨.polynomial 43,[366, 3, 354],⟨areaIndex (0,3,4),true,(92173/250000)⟩⟩,
   .regular ⟨.polynomial 51,[343, 367, 11],⟨areaIndex (0,5,7),false,(632091/1000000)⟩⟩, .regular ⟨.polynomial 23,[365, 11, 349],⟨areaIndex (0,4,5),true,(170091/500000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 28, 348],⟨areaIndex (0,5,7),true,(412011/1000000)⟩⟩, .regular ⟨.polynomial 44,[16, 5, 358],⟨areaIndex (2,3,4),true,(16091/50000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 313, 348],⟨areaIndex (3,8,9),false,(536541/1000000)⟩⟩, .regular ⟨.polynomial 46,[356, 17, 32],⟨areaIndex (3,8,9),true,(365309/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[354, 9, 350],⟨areaIndex (4,5,9),true,(70647/200000)⟩⟩, .regular ⟨.polynomial 47,[0],⟨areaIndex (3,4,9),false,(263451/500000)⟩⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (0,2,5),true,(170091/500000)⟩⟩, .regular ⟨.polynomial 48,[5],⟨areaIndex (2,4,5),false,(33909/50000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(33909/50000)⟩, ⟨areaIndex (0,2,5),true,(170091/500000)⟩, ⟨areaIndex (3,4,9),false,(263451/500000)⟩,
   ⟨areaIndex (4,5,9),true,(70647/200000)⟩, ⟨areaIndex (3,8,9),true,(365309/1000000)⟩, ⟨areaIndex (3,8,9),false,(536541/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(16091/50000)⟩, ⟨areaIndex (0,5,7),true,(412011/1000000)⟩, ⟨areaIndex (0,4,5),true,(170091/500000)⟩,
   ⟨areaIndex (0,5,7),false,(632091/1000000)⟩, ⟨areaIndex (0,3,4),true,(92173/250000)⟩, ⟨areaIndex (0,8,9),true,(48499/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,3,9, true⟩,[353, 21, 7, 377, 291, 362],⟨areaIndex (3,7,9),true,(29593/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[354, 19, 21, 30, 381, 369, 335],⟨areaIndex (2,8,9),true,(21119/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,5,9, true⟩,[36, 363, 38, 379, 373, 321, 40],⟨areaIndex (5,7,9),false,(250333/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,5,9, true⟩,[12, 359, 39, 23, 374, 0],⟨areaIndex (5,8,9),false,(243393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[4, 362, 23, 19, 319, 361, 28],⟨areaIndex (7,8,9),true,(3851/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[7, 362, 4, 370, 34, 379, 16],⟨areaIndex (0,7,8),true,(82447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[325, 360, 10, 24, 389, 7, 386],⟨areaIndex (0,2,8),true,(11261/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[326, 361, 11, 25, 360, 298],⟨areaIndex (0,3,8),false,(548743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[327, 362, 12, 26, 386, 379],⟨areaIndex (0,5,8),true,(154189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[14, 4, 8, 370, 27, 371],⟨areaIndex (3,5,7),true,(155061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[15, 5, 9, 371, 376, 368, 13],⟨areaIndex (4,5,7),true,(138107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[8, 6, 365, 367, 1, 373],⟨areaIndex (3,5,8),true,(31543/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(31543/200000)⟩, ⟨areaIndex (4,5,7),true,(138107/1000000)⟩, ⟨areaIndex (3,5,7),true,(155061/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(154189/1000000)⟩, ⟨areaIndex (0,3,8),false,(548743/1000000)⟩, ⟨areaIndex (0,2,8),true,(11261/50000)⟩,
   ⟨areaIndex (0,7,8),true,(82447/500000)⟩, ⟨areaIndex (7,8,9),true,(3851/25000)⟩, ⟨areaIndex (5,8,9),false,(243393/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(250333/500000)⟩, ⟨areaIndex (2,8,9),true,(21119/200000)⟩, ⟨areaIndex (3,7,9),true,(29593/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 31,[389, 6, 373],⟨areaIndex (0,3,8),true,(175447/500000)⟩⟩, .regular ⟨.polynomial 32,[387, 4, 371],⟨areaIndex (0,4,5),true,(340189/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[333, 2, 368],⟨areaIndex (3,8,9),false,(268211/500000)⟩⟩, .regular ⟨.polynomial 33,[376, 14, 10],⟨areaIndex (3,8,9),true,(91353/250000)⟩⟩,
   .regular ⟨.polynomial 34,[372, 370, 11],⟨areaIndex (5,7,9),true,(8501/25000)⟩⟩, .regular ⟨.polynomial 35,[400, 7, 394, 386, 370],⟨areaIndex (2,3,7),true,(115817/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[395, 380, 309, 8, 371],⟨areaIndex (3,7,9),true,(14797/125000)⟩⟩, .regular ⟨.polynomial 7,[7, 0, 381, 380, 4],⟨areaIndex (3,5,7),true,(155123/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[398, 374, 391, 8, 339],⟨areaIndex (0,5,8),true,(38561/250000)⟩⟩, .regular ⟨.polynomial 36,[390, 375, 355, 9, 340],⟨areaIndex (2,5,8),true,(106961/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 376, 384, 378, 19],⟨areaIndex (3,5,8),true,(78863/500000)⟩⟩, .regular ⟨.polynomial 15,[385, 405, 357, 33, 391, 9, 339],⟨areaIndex (0,4,9),true,(381441/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(381441/1000000)⟩, ⟨areaIndex (3,5,8),true,(78863/500000)⟩, ⟨areaIndex (2,5,8),true,(106961/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(38561/250000)⟩, ⟨areaIndex (3,5,7),true,(155123/1000000)⟩, ⟨areaIndex (3,7,9),true,(14797/125000)⟩,
   ⟨areaIndex (2,3,7),true,(115817/1000000)⟩, ⟨areaIndex (5,7,9),true,(8501/25000)⟩, ⟨areaIndex (3,8,9),true,(91353/250000)⟩,
   ⟨areaIndex (3,8,9),false,(268211/500000)⟩, ⟨areaIndex (0,4,5),true,(340189/1000000)⟩, ⟨areaIndex (0,3,8),true,(175447/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 38,[406, 1, 398, 393, 17, 390, 377],⟨areaIndex (2,4,8),true,(83217/500000)⟩⟩, .regular ⟨.polynomial 19,[399, 387, 36, 391, 1, 2, 378],⟨areaIndex (4,8,9),true,(167311/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[395, 383, 360, 391, 394, 15, 345],⟨areaIndex (2,4,7),true,(56517/500000)⟩⟩, .regular ⟨.polynomial 41,[410, 381, 405, 25, 28, 11, 343],⟨areaIndex (0,8,9),true,(15161/62500)⟩⟩,
   .regular ⟨.polynomial 51,[381, 405, 8],⟨areaIndex (0,5,7),false,(316007/500000)⟩⟩, .regular ⟨.polynomial 23,[403, 8, 387],⟨areaIndex (0,4,5),true,(85061/250000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 24, 386],⟨areaIndex (0,5,7),true,(206069/500000)⟩⟩, .regular ⟨.polynomial 44,[13, 4, 396],⟨areaIndex (2,3,4),true,(321851/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 351, 386],⟨areaIndex (3,8,9),false,(536411/1000000)⟩⟩, .regular ⟨.polynomial 46,[394, 14, 28],⟨areaIndex (3,8,9),true,(45677/125000)⟩⟩,
   .regular ⟨.polynomial 26,[392, 8, 388],⟨areaIndex (4,5,9),true,(353311/1000000)⟩⟩, .regular ⟨.polynomial 47,[0],⟨areaIndex (3,4,9),false,(263413/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(263413/500000)⟩, ⟨areaIndex (4,5,9),true,(353311/1000000)⟩, ⟨areaIndex (3,8,9),true,(45677/125000)⟩,
   ⟨areaIndex (3,8,9),false,(536411/1000000)⟩, ⟨areaIndex (2,3,4),true,(321851/1000000)⟩, ⟨areaIndex (0,5,7),true,(206069/500000)⟩,
   ⟨areaIndex (0,4,5),true,(85061/250000)⟩, ⟨areaIndex (0,5,7),false,(316007/500000)⟩, ⟨areaIndex (0,8,9),true,(15161/62500)⟩,
   ⟨areaIndex (2,4,7),true,(56517/500000)⟩, ⟨areaIndex (4,8,9),true,(167311/1000000)⟩, ⟨areaIndex (2,4,8),true,(83217/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 29,[6],⟨areaIndex (0,2,5),true,(85061/250000)⟩⟩, .regular ⟨.polynomial 48,[5],⟨areaIndex (2,4,5),false,(678149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,3,9, true⟩,[391, 18, 7, 415, 329, 400],⟨areaIndex (3,7,9),true,(59197/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,5,9, true⟩,[31, 400, 33, 416, 410, 358, 35],⟨areaIndex (5,7,9),false,(500471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,5,9, true⟩,[11, 396, 34, 19, 411, 0],⟨areaIndex (5,8,9),false,(48639/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[3, 399, 19, 16, 356, 398, 24],⟨areaIndex (7,8,9),true,(154087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[6, 399, 3, 407, 29, 416, 14],⟨areaIndex (0,7,8),true,(16493/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[362, 397, 9, 20, 426, 6, 423],⟨areaIndex (0,2,8),true,(225283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[363, 398, 10, 21, 397, 335],⟨areaIndex (0,3,8),false,(137139/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[12, 3, 6, 406, 22, 407],⟨areaIndex (3,5,7),true,(77567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[13, 4, 7, 407, 412, 404, 11],⟨areaIndex (4,5,7),true,(138131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[7, 5, 401, 403, 1, 409],⟨areaIndex (3,5,8),true,(15779/100000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(15779/100000)⟩, ⟨areaIndex (4,5,7),true,(138131/1000000)⟩, ⟨areaIndex (3,5,7),true,(77567/500000)⟩,
   ⟨areaIndex (0,3,8),false,(137139/250000)⟩, ⟨areaIndex (0,2,8),true,(225283/1000000)⟩, ⟨areaIndex (0,7,8),true,(16493/100000)⟩,
   ⟨areaIndex (7,8,9),true,(154087/1000000)⟩, ⟨areaIndex (5,8,9),false,(48639/200000)⟩, ⟨areaIndex (5,7,9),false,(500471/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(59197/500000)⟩, ⟨areaIndex (2,4,5),false,(678149/1000000)⟩, ⟨areaIndex (0,2,5),true,(85061/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 31,[425, 5, 409],⟨areaIndex (0,3,8),true,(35093/100000)⟩⟩, .regular ⟨.polynomial 3,[368, 1, 403],⟨areaIndex (3,8,9),false,(536347/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[406, 404, 8],⟨areaIndex (5,7,9),true,(340087/1000000)⟩⟩, .regular ⟨.polynomial 35,[434, 5, 428, 420, 404],⟨areaIndex (2,3,7),true,(115837/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[429, 414, 343, 6, 405],⟨areaIndex (3,7,9),true,(59199/500000)⟩⟩, .regular ⟨.polynomial 7,[5, 0, 415, 414, 3],⟨areaIndex (3,5,7),true,(4849/31250)⟩⟩,
   .regular ⟨.polynomial 11,[432, 408, 425, 6, 373],⟨areaIndex (0,5,8),true,(77139/500000)⟩⟩, .regular ⟨.polynomial 36,[424, 409, 389, 7, 374],⟨areaIndex (2,5,8),true,(26743/250000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 410, 418, 412, 16],⟨areaIndex (3,5,8),true,(39449/250000)⟩⟩, .regular ⟨.polynomial 38,[439, 0, 431, 426, 13, 423, 410],⟨areaIndex (2,4,8),true,(166471/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[427, 415, 392, 423, 426, 11, 377],⟨areaIndex (2,4,7),true,(113037/1000000)⟩⟩, .regular ⟨.polynomial 23,[433, 4, 417],⟨areaIndex (0,4,5),true,(170139/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(170139/500000)⟩, ⟨areaIndex (2,4,7),true,(113037/1000000)⟩, ⟨areaIndex (2,4,8),true,(166471/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(39449/250000)⟩, ⟨areaIndex (2,5,8),true,(26743/250000)⟩, ⟨areaIndex (0,5,8),true,(77139/500000)⟩,
   ⟨areaIndex (3,5,7),true,(4849/31250)⟩, ⟨areaIndex (3,7,9),true,(59199/500000)⟩, ⟨areaIndex (2,3,7),true,(115837/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(340087/1000000)⟩, ⟨areaIndex (3,8,9),false,(536347/1000000)⟩, ⟨areaIndex (0,3,8),true,(35093/100000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 24,[5, 17, 416],⟨areaIndex (0,5,7),true,(25763/62500)⟩⟩, .regular ⟨.polynomial 44,[9, 2, 426],⟨areaIndex (2,3,4),true,(160937/500000)⟩⟩,
   .regular ⟨.polynomial 25,[427, 9, 419],⟨areaIndex (3,4,9),true,(152199/500000)⟩⟩, .regular ⟨.polynomial 45,[6, 382, 417],⟨areaIndex (3,8,9),false,(536341/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[425, 11, 22],⟨areaIndex (3,8,9),true,(73097/200000)⟩⟩, .regular ⟨.polynomial 48,[3],⟨areaIndex (2,4,5),false,(339063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,3,9, true⟩,[419, 12, 5, 443, 357, 428],⟨areaIndex (3,7,9),true,(118407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,5,9, true⟩,[22, 428, 24, 444, 438, 386, 26],⟨areaIndex (5,7,9),false,(25017/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[2, 426, 12, 10, 383, 425, 17],⟨areaIndex (7,8,9),true,(77057/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[388, 18, 2, 15, 388],⟨areaIndex (3,5,7),false,(328643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[389, 424, 5, 13, 448, 441],⟨areaIndex (0,5,8),true,(154281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[7, 2, 4, 432, 14, 433],⟨areaIndex (3,5,7),true,(155173/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(155173/1000000)⟩, ⟨areaIndex (0,5,8),true,(154281/1000000)⟩, ⟨areaIndex (3,5,7),false,(328643/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(77057/500000)⟩, ⟨areaIndex (5,7,9),false,(25017/50000)⟩, ⟨areaIndex (3,7,9),true,(118407/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(339063/500000)⟩, ⟨areaIndex (3,8,9),true,(73097/200000)⟩, ⟨areaIndex (3,8,9),false,(536341/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(152199/500000)⟩, ⟨areaIndex (2,3,4),true,(160937/500000)⟩, ⟨areaIndex (0,5,7),true,(25763/62500)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[4, 3, 426, 428, 0, 434],⟨areaIndex (3,5,8),true,(78919/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(78919/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(35093/100000)⟩, ⟨areaIndex (0,4,5),true,(170139/500000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(154281/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(152199/500000)⟩, ⟨areaIndex (3,5,7),false,(328643/1000000)⟩, ⟨areaIndex (3,5,8),true,(78919/500000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(118407/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state35.contains) = true := by decide +kernel
  intro e he
  exact hb36 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpmmmStage0
