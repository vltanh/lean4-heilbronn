module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rpmmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(58137/200000)), ((21139/200000),(140411/250000)), ((106407/250000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(621621/1000000)), ((106987/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((170127/500000),(907/1000)), ((78403/250000),(875357/1000000)), ((144701/1000000),(672917/1000000)), ((444933/1000000),(907/1000)), ((788513/1000000),(1)), ((119863/1000000),(149017/200000))]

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
   Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,3,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (0,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(579500884443/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(864551231/1000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,4),false,(212604473493/250000000000)⟩, ⟨areaIndex (0,1,4),false,(115815682849/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(417384062809/1000000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(66525655179/200000000000)⟩, ⟨areaIndex (0,2,3),true,(30736537757/125000000000)⟩,
   ⟨areaIndex (0,1,9),true,(94513533719/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (579500884443/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (864551231/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (212604473493/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (115815682849/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (417384062809/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (66525655179/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (30736537757/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (94513533719/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (3,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,4,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 3 4 7 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 4 2 3 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 5 0 2 4 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 5 0 4 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 4 8 0 3 5 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 8 0 3 4 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 8 9 0 3 4 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,2,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,5,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,4,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,7,8,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(1,4,7)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,3,5) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,8,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 4 0 3 5 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 3 7 0 2 4 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,3,4,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,4,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,3,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def terms38 : SignedPoly := [((1),[(0,3,5),(2,3,5)]), ((-1023/1000),[(0,3,5)]), ((1023/1000),[(0,2,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   clause38_holds S hs,
   clause39_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 37, 20],⟨areaIndex (0,4,7),false,(662841/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 34, 20],⟨areaIndex (0,3,8),false,(662841/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 35, 11],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 19, 15],⟨areaIndex (3,4,8),false,(393501/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 36, 40, 38, 9],⟨areaIndex (0,7,9),true,(106603/1000000)⟩⟩, .regular ⟨.polynomial 5,[46, 23, 44, 31, 6],⟨areaIndex (0,3,9),true,(6319/62500)⟩⟩,
   .regular ⟨.polynomial 6,[45, 21, 43, 25, 4],⟨areaIndex (3,4,7),true,(5521/50000)⟩⟩, .regular ⟨.polynomial 7,[46, 18, 40, 0, 6],⟨areaIndex (3,4,8),true,(3527/31250)⟩⟩,
   .regular ⟨.polynomial 8,[41, 18, 40, 19, 7],⟨areaIndex (4,8,9),true,(5521/50000)⟩⟩, .regular ⟨.polynomial 9,[51, 32, 41, 39, 11],⟨areaIndex (0,2,9),true,(20331/200000)⟩⟩,
   .regular ⟨.polynomial 10,[21, 4, 18, 49, 1, 47, 8],⟨areaIndex (4,7,9),true,(127049/1000000)⟩⟩, .regular ⟨.polynomial 11,[39, 44, 27, 51, 38, 46, 16],⟨areaIndex (2,5,8),true,(112739/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(112739/1000000)⟩, ⟨areaIndex (4,7,9),true,(127049/1000000)⟩, ⟨areaIndex (0,2,9),true,(20331/200000)⟩,
   ⟨areaIndex (4,8,9),true,(5521/50000)⟩, ⟨areaIndex (3,4,8),true,(3527/31250)⟩, ⟨areaIndex (3,4,7),true,(5521/50000)⟩,
   ⟨areaIndex (0,3,9),true,(6319/62500)⟩, ⟨areaIndex (0,7,9),true,(106603/1000000)⟩, ⟨areaIndex (3,4,8),false,(393501/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,3,8),false,(662841/1000000)⟩, ⟨areaIndex (0,4,7),false,(662841/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[52, 28, 36, 50, 45, 40, 12],⟨areaIndex (0,2,8),true,(82569/500000)⟩⟩, .regular ⟨.polynomial 13,[47, 29, 24, 51, 46, 30, 13],⟨areaIndex (0,7,8),true,(52237/500000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 25, 31, 47, 51, 26, 10],⟨areaIndex (0,5,7),true,(54949/500000)⟩⟩, .regular ⟨.polynomial 15,[54, 23, 33, 1, 9, 26, 19],⟨areaIndex (3,7,8),true,(47527/500000)⟩⟩,
   .regular ⟨.polynomial 16,[55, 24, 50, 29, 53, 7, 13],⟨areaIndex (3,4,7),true,(29031/200000)⟩⟩, .regular ⟨.polynomial 17,[4, 50, 41],⟨areaIndex (0,2,4),true,(175569/500000)⟩⟩,
   .regular ⟨.polynomial 18,[23, 55, 1],⟨areaIndex (0,4,7),false,(305343/500000)⟩⟩, .regular ⟨.polynomial 19,[56, 4, 36],⟨areaIndex (0,3,5),true,(147949/500000)⟩⟩,
   .regular ⟨.polynomial 20,[53, 6, 31],⟨areaIndex (0,4,7),true,(145237/500000)⟩⟩, .regular ⟨.polynomial 21,[7, 16, 29],⟨areaIndex (0,8,9),true,(304077/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[46, 10, 34],⟨areaIndex (2,4,5),true,(298739/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 39, 35],⟨areaIndex (3,4,5),true,(18679/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(18679/62500)⟩, ⟨areaIndex (2,4,5),true,(298739/1000000)⟩, ⟨areaIndex (0,8,9),true,(304077/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(145237/500000)⟩, ⟨areaIndex (0,3,5),true,(147949/500000)⟩, ⟨areaIndex (0,4,7),false,(305343/500000)⟩,
   ⟨areaIndex (0,2,4),true,(175569/500000)⟩, ⟨areaIndex (3,4,7),true,(29031/200000)⟩, ⟨areaIndex (3,7,8),true,(47527/500000)⟩,
   ⟨areaIndex (0,5,7),true,(54949/500000)⟩, ⟨areaIndex (0,7,8),true,(52237/500000)⟩, ⟨areaIndex (0,2,8),true,(82569/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.support 24 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [3, 31] ⟨areaIndex (1,4,7),true,(3939/31250)⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (2,3,5),false,(43821/62500)⟩⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (2,3,4),false,(701261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,3, true⟩,[33, 51, 60, 14, 68, 32],⟨areaIndex (0,3,8),false,(79537/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[33, 11, 7, 65, 22, 60],⟨areaIndex (0,7,9),true,(110633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[1, 13, 15, 66, 19, 55, 50],⟨areaIndex (2,7,9),true,(60739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,4, false⟩,[11, 41, 16, 63, 69, 13],⟨areaIndex (3,4,8),true,(127793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[12, 42, 17, 64, 63, 20],⟨areaIndex (4,8,9),true,(25007/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,3, true⟩,[36, 0, 10, 65, 37, 26],⟨areaIndex (0,3,8),false,(156969/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[37, 1, 11, 66, 37],⟨areaIndex (0,8,9),false,(331051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 42, 5, 20, 73, 3, 52],⟨areaIndex (3,4,7),true,(183231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[38, 0, 10, 64, 78, 15, 70],⟨areaIndex (0,5,7),true,(121597/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(121597/1000000)⟩, ⟨areaIndex (3,4,7),true,(183231/1000000)⟩, ⟨areaIndex (0,8,9),false,(331051/500000)⟩,
   ⟨areaIndex (0,3,8),false,(156969/250000)⟩, ⟨areaIndex (4,8,9),true,(25007/200000)⟩, ⟨areaIndex (3,4,8),true,(127793/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(60739/500000)⟩, ⟨areaIndex (0,7,9),true,(110633/1000000)⟩, ⟨areaIndex (0,3,8),false,(79537/125000)⟩,
   ⟨areaIndex (2,3,4),false,(701261/1000000)⟩, ⟨areaIndex (2,3,5),false,(43821/62500)⟩, ⟨areaIndex (1,4,7),true,(3939/31250)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[36, 48, 52, 5, 9, 10],⟨areaIndex (2,3,8),false,(294347/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[37, 49, 53, 6, 65, 14],⟨areaIndex (2,5,8),true,(4597/40000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 49],⟨areaIndex (0,3,4),true,(86863/125000)⟩⟩, .regular ⟨.polynomial 0,[44, 76, 4],⟨areaIndex (0,4,7),false,(57261/100000)⟩⟩,
   .regular ⟨.polynomial 28,[77, 4, 57],⟨areaIndex (0,3,5),true,(307597/1000000)⟩⟩, .regular ⟨.polynomial 29,[65, 3, 53],⟨areaIndex (2,4,5),true,(12037/40000)⟩⟩,
   .regular ⟨.polynomial 30,[67, 12, 31],⟨areaIndex (2,4,9),true,(341527/1000000)⟩⟩, .regular ⟨.polynomial 31,[65, 13, 51],⟨areaIndex (2,8,9),true,(153739/500000)⟩⟩,
   .regular ⟨.polynomial 5,[85, 62, 5, 70, 17],⟨areaIndex (0,3,9),true,(62383/500000)⟩⟩, .regular ⟨.polynomial 7,[6, 56, 78, 10, 5],⟨areaIndex (3,4,8),true,(142621/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[79, 35, 78, 57, 6],⟨areaIndex (4,8,9),true,(2667/20000)⟩⟩, .regular ⟨.polynomial 32,[75, 59, 5, 63, 47],⟨areaIndex (2,5,8),true,(28819/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(28819/250000)⟩, ⟨areaIndex (4,8,9),true,(2667/20000)⟩, ⟨areaIndex (3,4,8),true,(142621/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(62383/500000)⟩, ⟨areaIndex (2,8,9),true,(153739/500000)⟩, ⟨areaIndex (2,4,9),true,(341527/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(12037/40000)⟩, ⟨areaIndex (0,3,5),true,(307597/1000000)⟩, ⟨areaIndex (0,4,7),false,(57261/100000)⟩,
   ⟨areaIndex (0,3,4),true,(86863/125000)⟩, ⟨areaIndex (2,5,8),true,(4597/40000)⟩, ⟨areaIndex (2,3,8),false,(294347/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 9,[90, 5, 80, 78, 50],⟨areaIndex (0,2,9),true,(108263/1000000)⟩⟩, .regular ⟨.polynomial 10,[60, 4, 57, 10, 2, 86, 16],⟨areaIndex (4,7,9),true,(141159/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 75, 67, 32, 87, 8, 23],⟨areaIndex (0,5,7),true,(31817/250000)⟩⟩, .regular ⟨.polynomial 12,[33, 67, 75, 10, 84, 79, 51],⟨areaIndex (0,2,8),true,(86349/500000)⟩⟩,
   .regular ⟨.polynomial 13,[31, 68, 63, 11, 85, 69, 52],⟨areaIndex (0,7,8),true,(22181/200000)⟩⟩, .regular ⟨.polynomial 34,[35, 67, 10, 90, 4, 18, 57],⟨areaIndex (2,3,7),true,(95729/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[15, 62, 72, 1, 9, 65, 58],⟨areaIndex (3,7,8),true,(98329/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 88, 79],⟨areaIndex (0,2,4),true,(179349/500000)⟩⟩,
   .regular ⟨.polynomial 35,[61, 89, 10],⟨areaIndex (0,3,8),false,(30661/50000)⟩⟩, .regular ⟨.polynomial 19,[94, 6, 74],⟨areaIndex (0,3,5),true,(78317/250000)⟩⟩,
   .regular ⟨.polynomial 20,[91, 5, 69],⟨areaIndex (0,4,7),true,(59381/200000)⟩⟩, .regular ⟨.polynomial 36,[92, 63, 12],⟨areaIndex (0,8,9),false,(653787/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(653787/1000000)⟩, ⟨areaIndex (0,4,7),true,(59381/200000)⟩, ⟨areaIndex (0,3,5),true,(78317/250000)⟩,
   ⟨areaIndex (0,3,8),false,(30661/50000)⟩, ⟨areaIndex (0,2,4),true,(179349/500000)⟩, ⟨areaIndex (3,7,8),true,(98329/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(95729/1000000)⟩, ⟨areaIndex (0,7,8),true,(22181/200000)⟩, ⟨areaIndex (0,2,8),true,(86349/500000)⟩,
   ⟨areaIndex (0,5,7),true,(31817/250000)⟩, ⟨areaIndex (4,7,9),true,(141159/1000000)⟩, ⟨areaIndex (0,2,9),true,(108263/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 21,[7, 31, 68],⟨areaIndex (0,8,9),true,(157269/500000)⟩⟩, .regular ⟨.polynomial 37,[7, 83, 6],⟨areaIndex (2,3,8),true,(143529/500000)⟩⟩,
   .regular ⟨.polynomial 22,[86, 14, 74],⟨areaIndex (2,4,5),true,(75319/250000)⟩⟩, .regular ⟨.polynomial 23,[17, 79, 75],⟨areaIndex (3,4,5),true,(328621/1000000)⟩⟩,
   .support 38 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [6, 38] ⟨areaIndex (0,2,5),true,(49281/500000)⟩, .support 39 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [21, 5] ⟨areaIndex (0,2,9),true,(27743/250000)⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,5),false,(671379/1000000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (2,3,4),false,(174681/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[73, 33, 9, 105, 23, 100],⟨areaIndex (0,7,9),true,(4787/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[12, 14, 16, 106, 3, 95, 25],⟨areaIndex (2,7,9),true,(128409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[30, 81, 17, 103, 102, 20],⟨areaIndex (4,8,9),true,(135641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[75, 0, 10, 104, 75],⟨areaIndex (0,8,9),false,(81437/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(81437/125000)⟩, ⟨areaIndex (4,8,9),true,(135641/1000000)⟩, ⟨areaIndex (2,7,9),true,(128409/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(4787/40000)⟩, ⟨areaIndex (2,3,4),false,(174681/250000)⟩, ⟨areaIndex (2,3,5),false,(671379/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(27743/250000)⟩, ⟨areaIndex (0,2,5),true,(49281/500000)⟩, ⟨areaIndex (3,4,5),true,(328621/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(75319/250000)⟩, ⟨areaIndex (2,3,8),true,(143529/500000)⟩, ⟨areaIndex (0,8,9),true,(157269/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 80, 3, 19, 33, 26, 90],⟨areaIndex (3,4,7),true,(37607/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[36, 18, 95, 19, 8, 15, 104],⟨areaIndex (0,5,7),true,(64363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[74, 86, 90, 28, 6, 7],⟨areaIndex (2,3,8),false,(579861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[75, 87, 91, 29, 103, 12],⟨areaIndex (2,5,8),true,(28833/250000)⟩⟩,
   .regular ⟨.polynomial 27,[21, 87],⟨areaIndex (0,3,4),true,(698179/1000000)⟩⟩, .regular ⟨.polynomial 0,[82, 114, 4],⟨areaIndex (0,4,7),false,(283903/500000)⟩⟩,
   .regular ⟨.polynomial 28,[115, 4, 95],⟨areaIndex (0,3,5),true,(157363/500000)⟩⟩, .regular ⟨.polynomial 29,[103, 3, 91],⟨areaIndex (2,4,5),true,(75333/250000)⟩⟩,
   .regular ⟨.polynomial 30,[105, 10, 30],⟨areaIndex (2,4,9),true,(45321/125000)⟩⟩, .regular ⟨.polynomial 31,[103, 11, 89],⟨areaIndex (2,8,9),true,(314409/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[123, 100, 5, 108, 14],⟨areaIndex (0,3,9),true,(25131/200000)⟩⟩, .regular ⟨.polynomial 7,[6, 94, 116, 10, 5],⟨areaIndex (3,4,8),true,(145151/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(145151/1000000)⟩, ⟨areaIndex (0,3,9),true,(25131/200000)⟩, ⟨areaIndex (2,8,9),true,(314409/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(45321/125000)⟩, ⟨areaIndex (2,4,5),true,(75333/250000)⟩, ⟨areaIndex (0,3,5),true,(157363/500000)⟩,
   ⟨areaIndex (0,4,7),false,(283903/500000)⟩, ⟨areaIndex (0,3,4),true,(698179/1000000)⟩, ⟨areaIndex (2,5,8),true,(28833/250000)⟩,
   ⟨areaIndex (2,3,8),false,(579861/1000000)⟩, ⟨areaIndex (0,5,7),true,(64363/500000)⟩, ⟨areaIndex (3,4,7),true,(37607/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 8,[117, 34, 116, 95, 6],⟨areaIndex (4,8,9),true,(136789/1000000)⟩⟩, .regular ⟨.polynomial 10,[96, 2, 93, 8, 0, 122, 28],⟨areaIndex (4,7,9),true,(72843/500000)⟩⟩,
   .regular ⟨.polynomial 11,[114, 119, 102, 30, 24, 121, 91],⟨areaIndex (2,5,8),true,(58239/500000)⟩⟩, .regular ⟨.polynomial 33,[8, 112, 104, 31, 124, 7, 19],⟨areaIndex (0,5,7),true,(129739/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[32, 104, 112, 9, 121, 116, 88],⟨areaIndex (0,2,8),true,(10941/62500)⟩⟩, .regular ⟨.polynomial 13,[30, 105, 100, 10, 122, 106, 89],⟨areaIndex (0,7,8),true,(113081/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[34, 104, 9, 127, 24, 17, 94],⟨areaIndex (2,3,7),true,(99921/1000000)⟩⟩, .regular ⟨.polynomial 15,[14, 99, 109, 1, 8, 102, 95],⟨areaIndex (3,7,8),true,(98999/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 125, 116],⟨areaIndex (0,2,4),true,(11283/31250)⟩⟩, .regular ⟨.polynomial 35,[98, 126, 9],⟨areaIndex (0,3,8),false,(61069/100000)⟩⟩,
   .regular ⟨.polynomial 19,[131, 6, 111],⟨areaIndex (0,3,5),true,(315739/1000000)⟩⟩, .regular ⟨.polynomial 20,[128, 5, 106],⟨areaIndex (0,4,7),true,(299081/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(299081/1000000)⟩, ⟨areaIndex (0,3,5),true,(315739/1000000)⟩, ⟨areaIndex (0,3,8),false,(61069/100000)⟩,
   ⟨areaIndex (0,2,4),true,(11283/31250)⟩, ⟨areaIndex (3,7,8),true,(98999/1000000)⟩, ⟨areaIndex (2,3,7),true,(99921/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(113081/1000000)⟩, ⟨areaIndex (0,2,8),true,(10941/62500)⟩, ⟨areaIndex (0,5,7),true,(129739/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(58239/500000)⟩, ⟨areaIndex (4,7,9),true,(72843/500000)⟩, ⟨areaIndex (4,8,9),true,(136789/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 36,[129, 100, 11],⟨areaIndex (0,8,9),false,(162587/250000)⟩⟩, .regular ⟨.polynomial 21,[7, 28, 105],⟨areaIndex (0,8,9),true,(81439/250000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 120, 6],⟨areaIndex (2,3,8),true,(3649/12500)⟩⟩, .regular ⟨.polynomial 22,[123, 12, 111],⟨areaIndex (2,4,5),true,(151239/500000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 116, 112],⟨areaIndex (3,4,5),true,(331151/1000000)⟩⟩, .support 38 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [6, 34] ⟨areaIndex (0,2,5),true,(27131/250000)⟩,
   .support 39 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [20, 5] ⟨areaIndex (0,2,9),true,(11453/100000)⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,5),false,(668849/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (2,3,4),false,(348761/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[110, 32, 9, 142, 22, 137],⟨areaIndex (0,7,9),true,(30077/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[12, 14, 16, 143, 3, 132, 24],⟨areaIndex (2,7,9),true,(130207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[29, 118, 17, 140, 139, 21],⟨areaIndex (4,8,9),true,(13753/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(13753/100000)⟩, ⟨areaIndex (2,7,9),true,(130207/1000000)⟩, ⟨areaIndex (0,7,9),true,(30077/250000)⟩,
   ⟨areaIndex (2,3,4),false,(348761/500000)⟩, ⟨areaIndex (2,3,5),false,(668849/1000000)⟩, ⟨areaIndex (0,2,9),true,(11453/100000)⟩,
   ⟨areaIndex (0,2,5),true,(27131/250000)⟩, ⟨areaIndex (3,4,5),true,(331151/1000000)⟩, ⟨areaIndex (2,4,5),true,(151239/500000)⟩,
   ⟨areaIndex (2,3,8),true,(3649/12500)⟩, ⟨areaIndex (0,8,9),true,(81439/250000)⟩, ⟨areaIndex (0,8,9),false,(162587/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[112, 0, 10, 141, 112],⟨areaIndex (0,8,9),false,(649607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 117, 3, 19, 32, 25, 127],⟨areaIndex (3,4,7),true,(189297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[35, 18, 132, 19, 8, 15, 141],⟨areaIndex (0,5,7),true,(65687/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[111, 123, 127, 27, 6, 7],⟨areaIndex (2,3,8),false,(723/1250)⟩⟩,
   .regular ⟨.polynomial 27,[20, 123],⟨areaIndex (0,3,4),true,(698849/1000000)⟩⟩, .regular ⟨.polynomial 0,[118, 150, 3],⟨areaIndex (0,4,7),false,(35409/62500)⟩⟩,
   .regular ⟨.polynomial 28,[151, 3, 131],⟨areaIndex (0,3,5),true,(158687/500000)⟩⟩, .regular ⟨.polynomial 30,[140, 8, 29],⟨areaIndex (2,4,9),true,(368893/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[138, 9, 124],⟨areaIndex (2,8,9),true,(316207/1000000)⟩⟩, .regular ⟨.polynomial 5,[158, 135, 4, 143, 12],⟨areaIndex (0,3,9),true,(125961/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 129, 151, 8, 4],⟨areaIndex (3,4,8),true,(145791/1000000)⟩⟩, .regular ⟨.polynomial 8,[152, 33, 151, 130, 5],⟨areaIndex (4,8,9),true,(137837/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(137837/1000000)⟩, ⟨areaIndex (3,4,8),true,(145791/1000000)⟩, ⟨areaIndex (0,3,9),true,(125961/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(316207/1000000)⟩, ⟨areaIndex (2,4,9),true,(368893/1000000)⟩, ⟨areaIndex (0,3,5),true,(158687/500000)⟩,
   ⟨areaIndex (0,4,7),false,(35409/62500)⟩, ⟨areaIndex (0,3,4),true,(698849/1000000)⟩, ⟨areaIndex (2,3,8),false,(723/1250)⟩,
   ⟨areaIndex (0,5,7),true,(65687/500000)⟩, ⟨areaIndex (3,4,7),true,(189297/1000000)⟩, ⟨areaIndex (0,8,9),false,(649607/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 10,[131, 2, 128, 7, 0, 157, 26],⟨areaIndex (4,7,9),true,(73299/500000)⟩⟩, .regular ⟨.polynomial 11,[149, 154, 137, 28, 22, 156, 126],⟨areaIndex (2,5,8),true,(117269/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[29, 138, 146, 7, 155, 150, 122],⟨areaIndex (0,2,8),true,(175859/1000000)⟩⟩, .regular ⟨.polynomial 13,[27, 139, 134, 8, 156, 140, 123],⟨areaIndex (0,7,8),true,(22771/200000)⟩⟩,
   .regular ⟨.polynomial 34,[31, 138, 8, 161, 21, 14, 128],⟨areaIndex (2,3,7),true,(101763/1000000)⟩⟩, .regular ⟨.polynomial 15,[12, 133, 143, 1, 7, 136, 129],⟨areaIndex (3,7,8),true,(6199/62500)⟩⟩,
   .regular ⟨.polynomial 17,[3, 159, 150],⟨areaIndex (0,2,4),true,(361859/1000000)⟩⟩, .regular ⟨.polynomial 35,[132, 160, 8],⟨areaIndex (0,3,8),false,(12201/20000)⟩⟩,
   .regular ⟨.polynomial 20,[161, 4, 139],⟨areaIndex (0,4,7),true,(59971/200000)⟩⟩, .regular ⟨.polynomial 36,[162, 133, 9],⟨areaIndex (0,8,9),false,(6493/10000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 24, 138],⟨areaIndex (0,8,9),true,(327163/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 153, 5],⟨areaIndex (2,3,8),true,(293947/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(293947/1000000)⟩, ⟨areaIndex (0,8,9),true,(327163/1000000)⟩, ⟨areaIndex (0,8,9),false,(6493/10000)⟩,
   ⟨areaIndex (0,4,7),true,(59971/200000)⟩, ⟨areaIndex (0,3,8),false,(12201/20000)⟩, ⟨areaIndex (0,2,4),true,(361859/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(6199/62500)⟩, ⟨areaIndex (2,3,7),true,(101763/1000000)⟩, ⟨areaIndex (0,7,8),true,(22771/200000)⟩,
   ⟨areaIndex (0,2,8),true,(175859/1000000)⟩, ⟨areaIndex (2,5,8),true,(117269/1000000)⟩, ⟨areaIndex (4,7,9),true,(73299/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 22,[156, 10, 144],⟨areaIndex (2,4,5),true,(303269/1000000)⟩⟩, .regular ⟨.polynomial 23,[14, 149, 145],⟨areaIndex (3,4,5),true,(331791/1000000)⟩⟩,
   .support 38 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [19, 30] ⟨areaIndex (0,2,5),true,(109871/1000000)⟩, .support 39 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [18, 5] ⟨areaIndex (0,2,9),true,(115509/1000000)⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,5),false,(668209/1000000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (2,3,4),false,(696731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[143, 28, 9, 175, 20, 170],⟨areaIndex (0,7,9),true,(120531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[11, 13, 15, 176, 3, 165, 22],⟨areaIndex (2,7,9),true,(65343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[26, 151, 16, 173, 172, 19],⟨areaIndex (4,8,9),true,(68993/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[145, 0, 10, 174, 145],⟨areaIndex (0,8,9),false,(649151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 150, 3, 18, 29, 23, 160],⟨areaIndex (3,4,7),true,(94799/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[31, 17, 165, 18, 8, 28, 174],⟨areaIndex (0,5,7),true,(131969/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(131969/1000000)⟩, ⟨areaIndex (3,4,7),true,(94799/500000)⟩, ⟨areaIndex (0,8,9),false,(649151/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(68993/500000)⟩, ⟨areaIndex (2,7,9),true,(65343/500000)⟩, ⟨areaIndex (0,7,9),true,(120531/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(696731/1000000)⟩, ⟨areaIndex (2,3,5),false,(668209/1000000)⟩, ⟨areaIndex (0,2,9),true,(115509/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(109871/1000000)⟩, ⟨areaIndex (3,4,5),true,(331791/1000000)⟩, ⟨areaIndex (2,4,5),true,(303269/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[144, 156, 160, 25, 6, 7],⟨areaIndex (2,3,8),false,(288871/500000)⟩⟩, .regular ⟨.polynomial 27,[19, 156],⟨areaIndex (0,3,4),true,(349517/500000)⟩⟩,
   .regular ⟨.polynomial 0,[151, 183, 3],⟨areaIndex (0,4,7),false,(566243/1000000)⟩⟩, .regular ⟨.polynomial 28,[184, 3, 164],⟨areaIndex (0,3,5),true,(317969/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[173, 8, 27],⟨areaIndex (2,4,9),true,(92571/250000)⟩⟩, .regular ⟨.polynomial 31,[171, 9, 157],⟨areaIndex (2,8,9),true,(158343/500000)⟩⟩,
   .regular ⟨.polynomial 5,[191, 168, 4, 176, 12],⟨areaIndex (0,3,9),true,(126129/1000000)⟩⟩, .regular ⟨.polynomial 7,[5, 162, 184, 8, 4],⟨areaIndex (3,4,8),true,(145949/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[185, 31, 184, 163, 5],⟨areaIndex (4,8,9),true,(6903/50000)⟩⟩, .regular ⟨.polynomial 10,[164, 2, 161, 7, 0, 190, 25],⟨areaIndex (4,7,9),true,(146839/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[182, 187, 170, 27, 22, 189, 159],⟨areaIndex (2,5,8),true,(5879/50000)⟩⟩, .regular ⟨.polynomial 12,[28, 171, 179, 7, 188, 183, 155],⟨areaIndex (0,2,8),true,(176083/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(176083/1000000)⟩, ⟨areaIndex (2,5,8),true,(5879/50000)⟩, ⟨areaIndex (4,7,9),true,(146839/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(6903/50000)⟩, ⟨areaIndex (3,4,8),true,(145949/1000000)⟩, ⟨areaIndex (0,3,9),true,(126129/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(158343/500000)⟩, ⟨areaIndex (2,4,9),true,(92571/250000)⟩, ⟨areaIndex (0,3,5),true,(317969/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(566243/1000000)⟩, ⟨areaIndex (0,3,4),true,(349517/500000)⟩, ⟨areaIndex (2,3,8),false,(288871/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 13,[27, 172, 167, 8, 189, 173, 156],⟨areaIndex (0,7,8),true,(4563/40000)⟩⟩, .regular ⟨.polynomial 34,[30, 171, 8, 194, 21, 14, 161],⟨areaIndex (2,3,7),true,(25561/250000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 166, 176, 1, 7, 169, 162],⟨areaIndex (3,7,8),true,(24811/250000)⟩⟩, .regular ⟨.polynomial 17,[3, 192, 183],⟨areaIndex (0,2,4),true,(362083/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[165, 193, 8],⟨areaIndex (0,3,8),false,(152473/250000)⟩⟩, .regular ⟨.polynomial 20,[194, 4, 172],⟨areaIndex (0,4,7),true,(12003/40000)⟩⟩,
   .regular ⟨.polynomial 36,[195, 166, 9],⟨areaIndex (0,8,9),false,(649077/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 24, 171],⟨areaIndex (0,8,9),true,(163803/500000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 186, 5],⟨areaIndex (2,3,8),true,(36811/125000)⟩⟩, .regular ⟨.polynomial 22,[189, 10, 177],⟨areaIndex (2,4,5),true,(15179/50000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 182, 178],⟨areaIndex (3,4,5),true,(331949/1000000)⟩⟩, .support 38 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [19, 30] ⟨areaIndex (0,2,5),true,(27569/250000)⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(27569/250000)⟩, ⟨areaIndex (3,4,5),true,(331949/1000000)⟩, ⟨areaIndex (2,4,5),true,(15179/50000)⟩,
   ⟨areaIndex (2,3,8),true,(36811/125000)⟩, ⟨areaIndex (0,8,9),true,(163803/500000)⟩, ⟨areaIndex (0,8,9),false,(649077/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(12003/40000)⟩, ⟨areaIndex (0,3,8),false,(152473/250000)⟩, ⟨areaIndex (0,2,4),true,(362083/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(24811/250000)⟩, ⟨areaIndex (2,3,7),true,(25561/250000)⟩, ⟨areaIndex (0,7,8),true,(4563/40000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.support 39 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [18, 5] ⟨areaIndex (0,2,9),true,(115753/1000000)⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,5),false,(668051/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (2,3,4),false,(34821/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[176, 28, 9, 208, 20, 203],⟨areaIndex (0,7,9),true,(120623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[11, 13, 15, 209, 3, 198, 22],⟨areaIndex (2,7,9),true,(130811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[26, 184, 16, 206, 205, 19],⟨areaIndex (4,8,9),true,(138099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[178, 0, 10, 207, 178],⟨areaIndex (0,8,9),false,(324519/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 183, 3, 18, 29, 23, 193],⟨areaIndex (3,4,7),true,(94839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[31, 17, 198, 18, 8, 28, 207],⟨areaIndex (0,5,7),true,(132181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[177, 189, 193, 25, 6, 7],⟨areaIndex (2,3,8),false,(72189/125000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 189],⟨areaIndex (0,3,4),true,(349547/500000)⟩⟩, .regular ⟨.polynomial 0,[184, 216, 3],⟨areaIndex (0,4,7),false,(566163/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(566163/1000000)⟩, ⟨areaIndex (0,3,4),true,(349547/500000)⟩, ⟨areaIndex (2,3,8),false,(72189/125000)⟩,
   ⟨areaIndex (0,5,7),true,(132181/1000000)⟩, ⟨areaIndex (3,4,7),true,(94839/500000)⟩, ⟨areaIndex (0,8,9),false,(324519/500000)⟩,
   ⟨areaIndex (4,8,9),true,(138099/1000000)⟩, ⟨areaIndex (2,7,9),true,(130811/1000000)⟩, ⟨areaIndex (0,7,9),true,(120623/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(34821/50000)⟩, ⟨areaIndex (2,3,5),false,(668051/1000000)⟩, ⟨areaIndex (0,2,9),true,(115753/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 28,[217, 3, 197],⟨areaIndex (0,3,5),true,(318181/1000000)⟩⟩, .regular ⟨.polynomial 30,[206, 8, 27],⟨areaIndex (2,4,9),true,(7413/20000)⟩⟩,
   .regular ⟨.polynomial 31,[204, 9, 190],⟨areaIndex (2,8,9),true,(316811/1000000)⟩⟩, .regular ⟨.polynomial 5,[224, 201, 4, 209, 12],⟨areaIndex (0,3,9),true,(126193/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 195, 217, 8, 4],⟨areaIndex (3,4,8),true,(18249/125000)⟩⟩, .regular ⟨.polynomial 8,[218, 31, 217, 196, 5],⟨areaIndex (4,8,9),true,(138119/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[197, 2, 194, 7, 0, 223, 25],⟨areaIndex (4,7,9),true,(29381/200000)⟩⟩, .regular ⟨.polynomial 11,[215, 220, 203, 27, 22, 222, 192],⟨areaIndex (2,5,8),true,(117663/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[28, 204, 212, 7, 221, 216, 188],⟨areaIndex (0,2,8),true,(176153/1000000)⟩⟩, .regular ⟨.polynomial 13,[27, 205, 200, 8, 222, 206, 189],⟨areaIndex (0,7,8),true,(3567/31250)⟩⟩,
   .regular ⟨.polynomial 34,[30, 204, 8, 227, 21, 14, 194],⟨areaIndex (2,3,7),true,(10237/100000)⟩⟩, .regular ⟨.polynomial 15,[12, 199, 209, 1, 7, 202, 195],⟨areaIndex (3,7,8),true,(19853/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(19853/200000)⟩, ⟨areaIndex (2,3,7),true,(10237/100000)⟩, ⟨areaIndex (0,7,8),true,(3567/31250)⟩,
   ⟨areaIndex (0,2,8),true,(176153/1000000)⟩, ⟨areaIndex (2,5,8),true,(117663/1000000)⟩, ⟨areaIndex (4,7,9),true,(29381/200000)⟩,
   ⟨areaIndex (4,8,9),true,(138119/1000000)⟩, ⟨areaIndex (3,4,8),true,(18249/125000)⟩, ⟨areaIndex (0,3,9),true,(126193/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(316811/1000000)⟩, ⟨areaIndex (2,4,9),true,(7413/20000)⟩, ⟨areaIndex (0,3,5),true,(318181/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 17,[3, 225, 216],⟨areaIndex (0,2,4),true,(362153/1000000)⟩⟩, .regular ⟨.polynomial 35,[198, 226, 8],⟨areaIndex (0,3,8),false,(609849/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[227, 4, 205],⟨areaIndex (0,4,7),true,(18759/62500)⟩⟩, .regular ⟨.polynomial 36,[228, 199, 9],⟨areaIndex (0,8,9),false,(324509/500000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 24, 204],⟨areaIndex (0,8,9),true,(327767/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 219, 5],⟨areaIndex (2,3,8),true,(58927/200000)⟩⟩,
   .regular ⟨.polynomial 22,[222, 10, 210],⟨areaIndex (2,4,5),true,(303663/1000000)⟩⟩, .regular ⟨.polynomial 23,[14, 215, 211],⟨areaIndex (3,4,5),true,(41499/125000)⟩⟩,
   .support 38 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [19, 30] ⟨areaIndex (0,2,5),true,(55199/500000)⟩, .support 39 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [18, 5] ⟨areaIndex (0,2,9),true,(115817/1000000)⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,5),false,(83501/125000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (2,3,4),false,(696337/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(696337/1000000)⟩, ⟨areaIndex (2,3,5),false,(83501/125000)⟩, ⟨areaIndex (0,2,9),true,(115817/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(55199/500000)⟩, ⟨areaIndex (3,4,5),true,(41499/125000)⟩, ⟨areaIndex (2,4,5),true,(303663/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(58927/200000)⟩, ⟨areaIndex (0,8,9),true,(327767/1000000)⟩, ⟨areaIndex (0,8,9),false,(324509/500000)⟩,
   ⟨areaIndex (0,4,7),true,(18759/62500)⟩, ⟨areaIndex (0,3,8),false,(609849/1000000)⟩, ⟨areaIndex (0,2,4),true,(362153/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[209, 28, 9, 241, 20, 236],⟨areaIndex (0,7,9),true,(7541/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[11, 13, 15, 242, 3, 231, 22],⟨areaIndex (2,7,9),true,(32711/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[26, 217, 16, 239, 238, 19],⟨areaIndex (4,8,9),true,(13813/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[211, 0, 10, 240, 211],⟨areaIndex (0,8,9),false,(649007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 216, 3, 18, 29, 23, 226],⟨areaIndex (3,4,7),true,(94851/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[31, 17, 231, 18, 8, 28, 240],⟨areaIndex (0,5,7),true,(33063/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[210, 222, 226, 25, 6, 7],⟨areaIndex (2,3,8),false,(11549/20000)⟩⟩, .regular ⟨.polynomial 27,[19, 222],⟨areaIndex (0,3,4),true,(139823/200000)⟩⟩,
   .regular ⟨.polynomial 0,[217, 249, 3],⟨areaIndex (0,4,7),false,(566139/1000000)⟩⟩, .regular ⟨.polynomial 28,[250, 3, 230],⟨areaIndex (0,3,5),true,(79563/250000)⟩⟩,
   .regular ⟨.polynomial 30,[239, 8, 27],⟨areaIndex (2,4,9),true,(370749/1000000)⟩⟩, .regular ⟨.polynomial 31,[237, 9, 223],⟨areaIndex (2,8,9),true,(79211/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(79211/250000)⟩, ⟨areaIndex (2,4,9),true,(370749/1000000)⟩, ⟨areaIndex (0,3,5),true,(79563/250000)⟩,
   ⟨areaIndex (0,4,7),false,(566139/1000000)⟩, ⟨areaIndex (0,3,4),true,(139823/200000)⟩, ⟨areaIndex (2,3,8),false,(11549/20000)⟩,
   ⟨areaIndex (0,5,7),true,(33063/250000)⟩, ⟨areaIndex (3,4,7),true,(94851/500000)⟩, ⟨areaIndex (0,8,9),false,(649007/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(13813/100000)⟩, ⟨areaIndex (2,7,9),true,(32711/250000)⟩, ⟨areaIndex (0,7,9),true,(7541/62500)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 5,[257, 234, 4, 242, 12],⟨areaIndex (0,3,9),true,(126211/1000000)⟩⟩, .regular ⟨.polynomial 7,[5, 228, 250, 8, 4],⟨areaIndex (3,4,8),true,(73003/500000)⟩⟩,
   .regular ⟨.polynomial 8,[251, 31, 250, 229, 5],⟨areaIndex (4,8,9),true,(27627/200000)⟩⟩, .regular ⟨.polynomial 10,[230, 2, 227, 7, 0, 256, 25],⟨areaIndex (4,7,9),true,(36731/250000)⟩⟩,
   .regular ⟨.polynomial 11,[248, 253, 236, 27, 22, 255, 225],⟨areaIndex (2,5,8),true,(117687/1000000)⟩⟩, .regular ⟨.polynomial 12,[28, 237, 245, 7, 254, 249, 221],⟨areaIndex (0,2,8),true,(11011/62500)⟩⟩,
   .regular ⟨.polynomial 13,[27, 238, 233, 8, 255, 239, 222],⟨areaIndex (0,7,8),true,(57083/500000)⟩⟩, .regular ⟨.polynomial 34,[30, 237, 8, 260, 21, 14, 227],⟨areaIndex (2,3,7),true,(20481/200000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 232, 242, 1, 7, 235, 228],⟨areaIndex (3,7,8),true,(99271/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 258, 249],⟨areaIndex (0,2,4),true,(5659/15625)⟩⟩,
   .regular ⟨.polynomial 35,[231, 259, 8],⟨areaIndex (0,3,8),false,(121967/200000)⟩⟩, .regular ⟨.polynomial 20,[260, 4, 238],⟨areaIndex (0,4,7),true,(150083/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(150083/500000)⟩, ⟨areaIndex (0,3,8),false,(121967/200000)⟩, ⟨areaIndex (0,2,4),true,(5659/15625)⟩,
   ⟨areaIndex (3,7,8),true,(99271/1000000)⟩, ⟨areaIndex (2,3,7),true,(20481/200000)⟩, ⟨areaIndex (0,7,8),true,(57083/500000)⟩,
   ⟨areaIndex (0,2,8),true,(11011/62500)⟩, ⟨areaIndex (2,5,8),true,(117687/1000000)⟩, ⟨areaIndex (4,7,9),true,(36731/250000)⟩,
   ⟨areaIndex (4,8,9),true,(27627/200000)⟩, ⟨areaIndex (3,4,8),true,(73003/500000)⟩, ⟨areaIndex (0,3,9),true,(126211/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 36,[261, 232, 9],⟨areaIndex (0,8,9),false,(324501/500000)⟩⟩, .regular ⟨.polynomial 21,[6, 24, 237],⟨areaIndex (0,8,9),true,(163911/500000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 252, 5],⟨areaIndex (2,3,8),true,(73669/250000)⟩⟩, .regular ⟨.polynomial 22,[255, 10, 243],⟨areaIndex (2,4,5),true,(303687/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 248, 244],⟨areaIndex (3,4,5),true,(166003/500000)⟩⟩, .support 38 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [19, 30] ⟨areaIndex (0,2,5),true,(27609/250000)⟩,
   .support 39 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [18, 5] ⟨areaIndex (0,2,9),true,(57917/500000)⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,5),false,(333997/500000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (2,3,4),false,(696313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[242, 28, 9, 274, 20, 269],⟨areaIndex (0,7,9),true,(60333/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[11, 13, 15, 275, 3, 264, 22],⟨areaIndex (2,7,9),true,(130853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[26, 250, 16, 272, 271, 19],⟨areaIndex (4,8,9),true,(138139/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(138139/1000000)⟩, ⟨areaIndex (2,7,9),true,(130853/1000000)⟩, ⟨areaIndex (0,7,9),true,(60333/500000)⟩,
   ⟨areaIndex (2,3,4),false,(696313/1000000)⟩, ⟨areaIndex (2,3,5),false,(333997/500000)⟩, ⟨areaIndex (0,2,9),true,(57917/500000)⟩,
   ⟨areaIndex (0,2,5),true,(27609/250000)⟩, ⟨areaIndex (3,4,5),true,(166003/500000)⟩, ⟨areaIndex (2,4,5),true,(303687/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(73669/250000)⟩, ⟨areaIndex (0,8,9),true,(163911/500000)⟩, ⟨areaIndex (0,8,9),false,(324501/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[244, 0, 10, 273, 244],⟨areaIndex (0,8,9),false,(324499/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 249, 3, 18, 29, 23, 259],⟨areaIndex (3,4,7),true,(18971/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[31, 17, 264, 18, 8, 28, 273],⟨areaIndex (0,5,7),true,(66137/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[243, 255, 259, 25, 6, 7],⟨areaIndex (2,3,8),false,(72179/125000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 255],⟨areaIndex (0,3,4),true,(699121/1000000)⟩⟩, .regular ⟨.polynomial 0,[250, 282, 3],⟨areaIndex (0,4,7),false,(566131/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[283, 3, 263],⟨areaIndex (0,3,5),true,(159137/500000)⟩⟩, .regular ⟨.polynomial 30,[272, 8, 27],⟨areaIndex (2,4,9),true,(370777/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[270, 9, 256],⟨areaIndex (2,8,9),true,(316853/1000000)⟩⟩, .regular ⟨.polynomial 5,[290, 267, 4, 275, 12],⟨areaIndex (0,3,9),true,(15777/125000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 261, 283, 8, 4],⟨areaIndex (3,4,8),true,(14601/100000)⟩⟩, .regular ⟨.polynomial 8,[284, 31, 283, 262, 5],⟨areaIndex (4,8,9),true,(138141/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(138141/1000000)⟩, ⟨areaIndex (3,4,8),true,(14601/100000)⟩, ⟨areaIndex (0,3,9),true,(15777/125000)⟩,
   ⟨areaIndex (2,8,9),true,(316853/1000000)⟩, ⟨areaIndex (2,4,9),true,(370777/1000000)⟩, ⟨areaIndex (0,3,5),true,(159137/500000)⟩,
   ⟨areaIndex (0,4,7),false,(566131/1000000)⟩, ⟨areaIndex (0,3,4),true,(699121/1000000)⟩, ⟨areaIndex (2,3,8),false,(72179/125000)⟩,
   ⟨areaIndex (0,5,7),true,(66137/500000)⟩, ⟨areaIndex (3,4,7),true,(18971/100000)⟩, ⟨areaIndex (0,8,9),false,(324499/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 10,[263, 2, 260, 7, 0, 289, 25],⟨areaIndex (4,7,9),true,(14693/100000)⟩⟩, .regular ⟨.polynomial 11,[281, 286, 269, 27, 22, 288, 258],⟨areaIndex (2,5,8),true,(58847/500000)⟩⟩,
   .regular ⟨.polynomial 12,[28, 270, 278, 7, 287, 282, 254],⟨areaIndex (0,2,8),true,(176183/1000000)⟩⟩, .regular ⟨.polynomial 13,[27, 271, 266, 8, 288, 272, 255],⟨areaIndex (0,7,8),true,(114173/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[30, 270, 8, 293, 21, 14, 260],⟨areaIndex (2,3,7),true,(20483/200000)⟩⟩, .regular ⟨.polynomial 15,[12, 265, 275, 1, 7, 268, 261],⟨areaIndex (3,7,8),true,(99273/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 291, 282],⟨areaIndex (0,2,4),true,(362183/1000000)⟩⟩, .regular ⟨.polynomial 35,[264, 292, 8],⟨areaIndex (0,3,8),false,(609831/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[293, 4, 271],⟨areaIndex (0,4,7),true,(300173/1000000)⟩⟩, .regular ⟨.polynomial 36,[294, 265, 9],⟨areaIndex (0,8,9),false,(162249/250000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 24, 270],⟨areaIndex (0,8,9),true,(327839/1000000)⟩⟩, .regular ⟨.polynomial 22,[287, 9, 275],⟨areaIndex (2,4,5),true,(151847/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(151847/500000)⟩, ⟨areaIndex (0,8,9),true,(327839/1000000)⟩, ⟨areaIndex (0,8,9),false,(162249/250000)⟩,
   ⟨areaIndex (0,4,7),true,(300173/1000000)⟩, ⟨areaIndex (0,3,8),false,(609831/1000000)⟩, ⟨areaIndex (0,2,4),true,(362183/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(99273/1000000)⟩, ⟨areaIndex (2,3,7),true,(20483/200000)⟩, ⟨areaIndex (0,7,8),true,(114173/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(176183/1000000)⟩, ⟨areaIndex (2,5,8),true,(58847/500000)⟩, ⟨areaIndex (4,7,9),true,(14693/100000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 23,[13, 280, 276],⟨areaIndex (3,4,5),true,(33201/100000)⟩⟩, .support 38 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [18, 29] ⟨areaIndex (0,2,5),true,(6903/62500)⟩,
   .support 39 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [17, 4] ⟨areaIndex (0,2,9),true,(115839/1000000)⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,5),false,(66799/100000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (2,3,4),false,(348153/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[274, 27, 8, 306, 19, 301],⟨areaIndex (0,7,9),true,(30167/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[10, 12, 14, 307, 3, 296, 21],⟨areaIndex (2,7,9),true,(26171/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[25, 282, 15, 304, 303, 18],⟨areaIndex (4,8,9),true,(69071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[276, 0, 9, 305, 276],⟨areaIndex (0,8,9),false,(129799/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 281, 3, 17, 28, 22, 291],⟨areaIndex (3,4,7),true,(11857/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[30, 16, 296, 17, 8, 27, 305],⟨areaIndex (0,5,7),true,(132281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[275, 287, 291, 24, 6, 7],⟨areaIndex (2,3,8),false,(577427/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(577427/1000000)⟩, ⟨areaIndex (0,5,7),true,(132281/1000000)⟩, ⟨areaIndex (3,4,7),true,(11857/62500)⟩,
   ⟨areaIndex (0,8,9),false,(129799/200000)⟩, ⟨areaIndex (4,8,9),true,(69071/500000)⟩, ⟨areaIndex (2,7,9),true,(26171/200000)⟩,
   ⟨areaIndex (0,7,9),true,(30167/250000)⟩, ⟨areaIndex (2,3,4),false,(348153/500000)⟩, ⟨areaIndex (2,3,5),false,(66799/100000)⟩,
   ⟨areaIndex (0,2,9),true,(115839/1000000)⟩, ⟨areaIndex (0,2,5),true,(6903/62500)⟩, ⟨areaIndex (3,4,5),true,(33201/100000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 27,[18, 287],⟨areaIndex (0,3,4),true,(699123/1000000)⟩⟩, .regular ⟨.polynomial 28,[314, 2, 294],⟨areaIndex (0,3,5),true,(318281/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[303, 7, 25],⟨areaIndex (2,4,9),true,(74157/200000)⟩⟩, .regular ⟨.polynomial 5,[320, 297, 2, 305, 10],⟨areaIndex (0,3,9),true,(63109/500000)⟩⟩,
   .regular ⟨.polynomial 13,[19, 296, 291, 2, 313, 297, 280],⟨areaIndex (0,7,8),true,(1784/15625)⟩⟩, .regular ⟨.polynomial 34,[22, 295, 2, 318, 14, 7, 285],⟨areaIndex (2,3,7),true,(51209/500000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 290, 300, 1, 2, 293, 286],⟨areaIndex (3,7,8),true,(49637/500000)⟩⟩, .regular ⟨.polynomial 20,[316, 2, 294],⟨areaIndex (0,4,7),true,(18761/62500)⟩⟩,
   .support 38 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [6, 16] ⟨areaIndex (0,2,5),true,(27613/250000)⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[9, 2, 307, 3, 0, 7, 316],⟨areaIndex (0,5,7),true,(33071/250000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 297],⟨areaIndex (0,3,4),true,(174781/250000)⟩⟩, .regular ⟨.polynomial 28,[324, 1, 304],⟨areaIndex (0,3,5),true,(79571/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(79571/250000)⟩, ⟨areaIndex (0,3,4),true,(174781/250000)⟩, ⟨areaIndex (0,5,7),true,(33071/250000)⟩,
   ⟨areaIndex (0,2,5),true,(27613/250000)⟩, ⟨areaIndex (0,4,7),true,(18761/62500)⟩, ⟨areaIndex (3,7,8),true,(49637/500000)⟩,
   ⟨areaIndex (2,3,7),true,(51209/500000)⟩, ⟨areaIndex (0,7,8),true,(1784/15625)⟩, ⟨areaIndex (0,3,9),true,(63109/500000)⟩,
   ⟨areaIndex (2,4,9),true,(74157/200000)⟩, ⟨areaIndex (0,3,5),true,(318281/1000000)⟩, ⟨areaIndex (0,3,4),true,(699123/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 13,[4, 304, 299, 0, 321, 305, 288],⟨areaIndex (0,7,8),true,(114177/1000000)⟩⟩, .regular ⟨.polynomial 20,[322, 0, 300],⟨areaIndex (0,4,7),true,(300177/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(300177/1000000)⟩, ⟨areaIndex (0,7,8),true,(114177/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(174781/250000)⟩, ⟨areaIndex (0,3,5),true,(79571/250000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(300177/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmmmpmStage0
