module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(589857/1000000)), ((53829/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((69101/500000),(788577/1000000)), ((184319/1000000),(177037/250000)), ((21133/200000),(602577/1000000)), ((99879/250000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(110421/200000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(16206710209/25000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(10002339/12500000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (16206710209/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (10002339/12500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,4)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

def relation2 : Relation := .fan (0,1,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,4,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,2,4,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨7,0,2,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,0,4,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 7 0 4 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 8 0 1 2 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 8 0 1 2 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 8 0 1 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 9 0 1 2 4

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 9 0 1 4 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,1,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,7,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (1,4,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,4,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (2,7,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def terms24 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-1),[(4,7,9),(2,4,9)]), ((-1023/1000),[(4,7,9)]), ((1023/1000),[(2,4,7)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms26 : SignedPoly := [((1),[(4,7,9),(1,4,7)]), ((-1023/1000),[(4,7,9)]), ((-1023/1000),[(1,4,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 9) (c := 2) (d := 1) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,1,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,2,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,8,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (1,4,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,4,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,8,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (4,5,7) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨7,0,1,8,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨7,2,4,8,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨8,2,4,7,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 0 4 2 5 7 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 1 4 2 5 7 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 7 9 0 2 4 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,2,4,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,4,8,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,4,5,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (2,4,8,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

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
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hbox hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 11],⟨areaIndex (0,7,8),false,(100169/500000)⟩⟩, .regular ⟨.polynomial 0,[5, 19],⟨areaIndex (1,7,8),false,(100169/500000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 7],⟨areaIndex (4,7,8),false,(280287/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 23, 15],⟨areaIndex (0,1,8),false,(107047/250000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 24, 20],⟨areaIndex (4,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 4,[32, 24, 31, 28, 8],⟨areaIndex (0,1,9),true,(146423/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[32, 22, 0, 26, 7],⟨areaIndex (0,1,8),true,(235467/1000000)⟩⟩, .regular ⟨.polynomial 6,[31, 23, 30, 27, 8],⟨areaIndex (0,2,8),true,(114911/500000)⟩⟩,
   .regular ⟨.polynomial 7,[35, 17, 32, 23, 10],⟨areaIndex (1,2,4),true,(56451/500000)⟩⟩, .regular ⟨.polynomial 8,[33, 22, 30, 0, 13],⟨areaIndex (2,4,7),true,(120023/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[31, 18, 28, 0, 7],⟨areaIndex (0,2,7),true,(33099/250000)⟩⟩, .regular ⟨.polynomial 10,[0, 16, 28, 19, 10],⟨areaIndex (2,7,9),true,(13079/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(13079/125000)⟩, ⟨areaIndex (0,2,7),true,(33099/250000)⟩, ⟨areaIndex (2,4,7),true,(120023/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(56451/500000)⟩, ⟨areaIndex (0,2,8),true,(114911/500000)⟩, ⟨areaIndex (0,1,8),true,(235467/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(146423/1000000)⟩, ⟨areaIndex (4,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,1,8),false,(107047/250000)⟩,
   ⟨areaIndex (4,7,8),false,(280287/1000000)⟩, ⟨areaIndex (1,7,8),false,(100169/500000)⟩, ⟨areaIndex (0,7,8),false,(100169/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[33, 17, 29, 19, 11],⟨areaIndex (4,7,9),true,(10793/62500)⟩⟩, .regular ⟨.polynomial 12,[33, 1, 29, 3, 32, 21, 8],⟨areaIndex (0,2,7),true,(212067/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[41, 21, 5, 32, 40, 22, 17],⟨areaIndex (1,7,8),true,(94933/1000000)⟩⟩, .regular ⟨.polynomial 14,[42, 20, 30, 33, 9, 23, 13],⟨areaIndex (0,2,9),true,(30863/200000)⟩⟩,
   .regular ⟨.polynomial 15,[42, 22, 38, 1, 41, 23, 16],⟨areaIndex (0,7,8),true,(93037/1000000)⟩⟩, .regular ⟨.polynomial 16,[44, 4, 8, 34, 43, 5, 20],⟨areaIndex (1,7,9),true,(7031/62500)⟩⟩,
   .regular ⟨.polynomial 17,[44, 23, 30, 35, 38, 0, 14],⟨areaIndex (4,7,9),true,(235763/1000000)⟩⟩, .regular ⟨.polynomial 18,[23, 12, 39],⟨areaIndex (1,4,8),false,(471721/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[23, 12, 40],⟨areaIndex (2,4,8),false,(111751/200000)⟩⟩, .regular ⟨.polynomial 20,[4, 38, 26],⟨areaIndex (0,8,9),true,(279037/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 7, 29],⟨areaIndex (1,4,7),false,(70947/250000)⟩⟩, .regular ⟨.polynomial 21,[36, 8, 30],⟨areaIndex (1,4,8),true,(280933/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(280933/1000000)⟩, ⟨areaIndex (1,4,7),false,(70947/250000)⟩, ⟨areaIndex (0,8,9),true,(279037/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(111751/200000)⟩, ⟨areaIndex (1,4,8),false,(471721/1000000)⟩, ⟨areaIndex (4,7,9),true,(235763/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(7031/62500)⟩, ⟨areaIndex (0,7,8),true,(93037/1000000)⟩, ⟨areaIndex (0,2,9),true,(30863/200000)⟩,
   ⟨areaIndex (1,7,8),true,(94933/1000000)⟩, ⟨areaIndex (0,2,7),true,(212067/1000000)⟩, ⟨areaIndex (4,7,9),true,(10793/62500)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[14, 32, 31],⟨areaIndex (2,4,8),true,(306023/1000000)⟩⟩, .regular ⟨.polynomial 23,[33, 13, 30],⟨areaIndex (2,8,9),true,(36329/125000)⟩⟩,
   .regular ⟨.polynomial 24,[36],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .support 25 ⟨areaIndex (4,7,9), areaIndex (2,4,9), areaIndex (2,4,7), (1023/1000)⟩ [8, 0] ⟨areaIndex (2,4,7),true,(165241/1000000)⟩,
   .support 26 ⟨areaIndex (4,7,9), areaIndex (1,4,7), areaIndex (1,4,9), (1023/1000)⟩ [9, 5] ⟨areaIndex (1,4,9),true,(4259/25000)⟩, .support 27 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [3, 8] ⟨areaIndex (2,4,9),true,(13189/100000)⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[34, 6, 50, 23, 34],⟨areaIndex (0,1,8),false,(85251/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,5, false⟩,[35, 7, 51, 24, 53, 45],⟨areaIndex (4,5,8),true,(113309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[36, 8, 52, 25, 51, 3],⟨areaIndex (4,8,9),true,(65863/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[34, 0, 11, 53, 59, 27],⟨areaIndex (0,1,8),true,(29437/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,2, false⟩,[35, 1, 12, 54, 58, 18],⟨areaIndex (0,2,8),true,(23633/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, true⟩,[36, 2, 13, 55, 39, 6],⟨areaIndex (1,4,8),false,(88789/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(88789/200000)⟩, ⟨areaIndex (0,2,8),true,(23633/100000)⟩, ⟨areaIndex (0,1,8),true,(29437/125000)⟩,
   ⟨areaIndex (4,8,9),true,(65863/250000)⟩, ⟨areaIndex (4,5,8),true,(113309/1000000)⟩, ⟨areaIndex (0,1,8),false,(85251/200000)⟩,
   ⟨areaIndex (2,4,9),true,(13189/100000)⟩, ⟨areaIndex (1,4,9),true,(4259/25000)⟩, ⟨areaIndex (2,4,7),true,(165241/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,8,9),true,(36329/125000)⟩, ⟨areaIndex (2,4,8),true,(306023/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[37, 3, 14, 56, 39, 6],⟨areaIndex (2,4,8),false,(123749/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[38, 4, 15, 57, 39, 10],⟨areaIndex (2,8,9),false,(471257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,4,9, false⟩,[39, 5, 16, 58, 39],⟨areaIndex (4,8,9),false,(5081/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[3, 46, 24, 52, 54, 9, 13],⟨areaIndex (2,7,9),true,(142717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[3, 47, 48, 12, 67, 66, 6],⟨areaIndex (0,1,7),true,(63371/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,8, true⟩,[4, 48, 49, 13, 4],⟨areaIndex (4,7,8),false,(47351/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[4, 47, 2, 50, 66, 62, 61],⟨areaIndex (0,4,7),true,(10319/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,8, true⟩,[5, 48, 3, 51, 8, 21],⟨areaIndex (0,7,8),true,(12713/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[6, 49, 4, 52, 19, 11],⟨areaIndex (4,7,8),true,(56191/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[7, 50, 5, 53, 18, 6],⟨areaIndex (4,7,9),false,(183973/500000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 31],⟨areaIndex (0,1,4),true,(703487/1000000)⟩⟩, .regular ⟨.polynomial 0,[51, 32],⟨areaIndex (0,7,8),false,(39681/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(39681/200000)⟩, ⟨areaIndex (0,1,4),true,(703487/1000000)⟩, ⟨areaIndex (4,7,9),false,(183973/500000)⟩,
   ⟨areaIndex (4,7,8),true,(56191/500000)⟩, ⟨areaIndex (0,7,8),true,(12713/125000)⟩, ⟨areaIndex (0,4,7),true,(10319/31250)⟩,
   ⟨areaIndex (4,7,8),false,(47351/200000)⟩, ⟨areaIndex (0,1,7),true,(63371/250000)⟩, ⟨areaIndex (2,7,9),true,(142717/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(5081/10000)⟩, ⟨areaIndex (2,8,9),false,(471257/1000000)⟩, ⟨areaIndex (2,4,8),false,(123749/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 1,[3, 53],⟨areaIndex (0,4,9),true,(89029/125000)⟩⟩, .regular ⟨.polynomial 28,[34, 55],⟨areaIndex (1,4,5),true,(694783/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[54, 9, 63],⟨areaIndex (0,4,7),false,(56713/125000)⟩⟩, .regular ⟨.polynomial 30,[37, 8, 23],⟨areaIndex (0,2,4),true,(176879/250000)⟩⟩,
   .regular ⟨.polynomial 30,[55, 9, 24],⟨areaIndex (0,2,7),false,(24133/62500)⟩⟩, .regular ⟨.polynomial 31,[9, 70, 58],⟨areaIndex (0,8,9),true,(35963/125000)⟩⟩,
   .regular ⟨.polynomial 32,[67, 39, 9],⟨areaIndex (1,4,8),true,(60063/200000)⟩⟩, .regular ⟨.polynomial 33,[27, 63, 10],⟨areaIndex (2,4,8),true,(370623/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[64, 16, 61],⟨areaIndex (2,8,9),true,(328717/1000000)⟩⟩, .regular ⟨.polynomial 35,[25, 12, 63],⟨areaIndex (4,5,7),true,(318691/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[85, 28, 6, 73, 60],⟨areaIndex (1,2,4),true,(6021/50000)⟩⟩, .regular ⟨.polynomial 36,[79, 29, 10, 3, 62],⟨areaIndex (4,8,9),true,(156671/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(156671/500000)⟩, ⟨areaIndex (1,2,4),true,(6021/50000)⟩, ⟨areaIndex (4,5,7),true,(318691/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(328717/1000000)⟩, ⟨areaIndex (2,4,8),true,(370623/1000000)⟩, ⟨areaIndex (1,4,8),true,(60063/200000)⟩,
   ⟨areaIndex (0,8,9),true,(35963/125000)⟩, ⟨areaIndex (0,2,7),false,(24133/62500)⟩, ⟨areaIndex (0,2,4),true,(176879/250000)⟩,
   ⟨areaIndex (0,4,7),false,(56713/125000)⟩, ⟨areaIndex (1,4,5),true,(694783/1000000)⟩, ⟨areaIndex (0,4,9),true,(89029/125000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[19, 65, 77, 45, 12],⟨areaIndex (1,7,9),true,(40829/250000)⟩⟩, .regular ⟨.polynomial 9,[18, 69, 17, 33, 8],⟨areaIndex (4,7,8),true,(24611/200000)⟩⟩,
   .regular ⟨.polynomial 11,[19, 67, 79, 0, 16],⟨areaIndex (0,7,8),true,(28641/250000)⟩⟩, .regular ⟨.polynomial 38,[35, 69, 71, 5, 21],⟨areaIndex (2,5,7),true,(190093/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[36, 69, 72, 45, 22],⟨areaIndex (2,7,9),true,(78759/500000)⟩⟩, .regular ⟨.polynomial 40,[9, 70, 73, 5, 27],⟨areaIndex (4,7,8),true,(2109/15625)⟩⟩,
   .regular ⟨.polynomial 41,[2, 86, 72, 14, 74, 88, 15],⟨areaIndex (2,5,8),true,(101527/500000)⟩⟩, .regular ⟨.polynomial 42,[73, 8, 75, 17, 0, 80, 31],⟨areaIndex (2,5,7),true,(213309/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[88, 3, 14, 40, 19, 76, 15],⟨areaIndex (4,8,9),true,(166301/500000)⟩⟩, .regular ⟨.polynomial 17,[22, 74, 14, 86, 89, 8, 38],⟨areaIndex (4,7,9),true,(3183/12500)⟩⟩,
   .regular ⟨.polynomial 43,[18, 75, 14, 87, 90, 5, 24],⟨areaIndex (0,2,8),true,(312317/1000000)⟩⟩, .regular ⟨.polynomial 19,[74, 0, 91],⟨areaIndex (2,4,8),false,(23813/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(23813/50000)⟩, ⟨areaIndex (0,2,8),true,(312317/1000000)⟩, ⟨areaIndex (4,7,9),true,(3183/12500)⟩,
   ⟨areaIndex (4,8,9),true,(166301/500000)⟩, ⟨areaIndex (2,5,7),true,(213309/1000000)⟩, ⟨areaIndex (2,5,8),true,(101527/500000)⟩,
   ⟨areaIndex (4,7,8),true,(2109/15625)⟩, ⟨areaIndex (2,7,9),true,(78759/500000)⟩, ⟨areaIndex (2,5,7),true,(190093/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(28641/250000)⟩, ⟨areaIndex (4,7,8),true,(24611/200000)⟩, ⟨areaIndex (1,7,9),true,(40829/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[75, 23, 45],⟨areaIndex (0,2,9),false,(95069/200000)⟩⟩, .regular ⟨.polynomial 45,[93, 19, 4],⟨areaIndex (0,4,9),true,(356653/500000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 91, 79],⟨areaIndex (0,8,9),true,(75141/250000)⟩⟩, .regular ⟨.polynomial 46,[47, 7, 17],⟨areaIndex (2,4,5),true,(697241/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[48, 84, 10],⟨areaIndex (2,4,8),true,(393217/1000000)⟩⟩, .regular ⟨.polynomial 47,[5, 20, 8],⟨areaIndex (2,4,9),true,(185059/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (2,4,9),false,(302759/1000000)⟩⟩, .support 25 ⟨areaIndex (4,7,9), areaIndex (2,4,9), areaIndex (2,4,7), (1023/1000)⟩ [9, 0] ⟨areaIndex (2,4,7),true,(89639/500000)⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[83, 3, 100, 9, 7, 1],⟨areaIndex (2,8,9),false,(182029/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[84, 4, 101, 10, 7, 3],⟨areaIndex (4,8,9),true,(84421/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[83, 0, 7, 102, 85, 4],⟨areaIndex (2,4,8),false,(93563/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,8,9, false⟩,[0, 17, 91, 3, 2, 1],⟨areaIndex (7,8,9),false,(85039/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(85039/1000000)⟩, ⟨areaIndex (2,4,8),false,(93563/200000)⟩, ⟨areaIndex (4,8,9),true,(84421/250000)⟩,
   ⟨areaIndex (2,8,9),false,(182029/500000)⟩, ⟨areaIndex (2,4,7),true,(89639/500000)⟩, ⟨areaIndex (2,4,9),false,(302759/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(185059/1000000)⟩, ⟨areaIndex (2,4,8),true,(393217/1000000)⟩, ⟨areaIndex (2,4,5),true,(697241/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(75141/250000)⟩, ⟨areaIndex (0,4,9),true,(356653/500000)⟩, ⟨areaIndex (0,2,9),false,(95069/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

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
  exact false_of_endpoints (l := 89) (u := 0)
    (index := areaIndex (7,8,9)) (low := (93/1000))
    (high := (85039/1000000)) hb7
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpppmpStage0
