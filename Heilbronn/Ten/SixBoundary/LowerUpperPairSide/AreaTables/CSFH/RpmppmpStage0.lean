module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rpmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(313341/500000)), ((21139/200000),(589857/1000000)), ((100247/200000),(881577/1000000)), ((83193/200000),(907/1000)), ((100247/200000),(881577/1000000)), ((493181/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((42569/200000),(788577/1000000)), ((137943/500000),(366959/500000)), ((122549/1000000),(602577/1000000)), ((134913/250000),(907/1000)), ((71/100),(1)), ((119863/1000000),(35801/50000))]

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
   Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) false, Bracket.fact (1,4,7) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (0,3,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(417963781243/500000000000)⟩, ⟨areaIndex (3,4,5),false,(17965339051/31250000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(99753/200000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(9658408413/12500000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(13284660949/31250000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(13988581309/31250000000)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(100247/200000)⟩,
   ⟨areaIndex (0,2,3),true,(26827968597/100000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (417963781243/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (17965339051/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (99753/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (9658408413/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (13284660949/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (13988581309/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (100247/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (26827968597/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,1,3,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 4 2 5 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 8 1 4 5 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 7 8 0 2 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 8 1 2 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (1,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,4,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (2,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (3,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def terms18 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,3,4) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,3,5) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,3,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,8,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (3,4,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,3,4,8,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 8 0 3 7 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 7 8 0 2 3 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,4,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,4,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 3 5 2 4 7 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (4,5,7,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,4,8) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 5 8 2 3 4 9

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (4,5,8,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 27, 13],⟨areaIndex (1,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 23, 14],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[49, 32, 48, 37, 11],⟨areaIndex (1,2,5),true,(23681/250000)⟩⟩, .regular ⟨.polynomial 3,[28, 21, 27, 22, 6],⟨areaIndex (3,5,9),true,(16411/125000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 18, 33, 27, 8],⟨areaIndex (2,4,7),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 5,[37, 18, 33, 24, 9],⟨areaIndex (3,4,8),true,(25913/250000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 29, 47, 3, 10],⟨areaIndex (0,2,5),true,(10319/100000)⟩⟩, .regular ⟨.polynomial 7,[38, 20, 37, 23, 8],⟨areaIndex (1,5,8),true,(92341/500000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 21, 31, 24, 9],⟨areaIndex (2,5,8),true,(90519/500000)⟩⟩, .regular ⟨.polynomial 9,[20, 44, 30, 39, 0, 38, 8],⟨areaIndex (2,5,7),true,(32357/250000)⟩⟩,
   .regular ⟨.polynomial 10,[40, 31, 24, 44, 39, 1, 8],⟨areaIndex (1,5,7),true,(154297/1000000)⟩⟩, .regular ⟨.polynomial 11,[55, 22, 52, 32, 4, 23, 13],⟨areaIndex (0,7,8),true,(46597/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(46597/500000)⟩, ⟨areaIndex (1,5,7),true,(154297/1000000)⟩, ⟨areaIndex (2,5,7),true,(32357/250000)⟩,
   ⟨areaIndex (2,5,8),true,(90519/500000)⟩, ⟨areaIndex (1,5,8),true,(92341/500000)⟩, ⟨areaIndex (0,2,5),true,(10319/100000)⟩,
   ⟨areaIndex (3,4,8),true,(25913/250000)⟩, ⟨areaIndex (2,4,7),true,(25661/250000)⟩, ⟨areaIndex (3,5,9),true,(16411/125000)⟩,
   ⟨areaIndex (1,2,5),true,(23681/250000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (1,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 23, 42, 33, 9, 24, 14],⟨areaIndex (1,7,8),true,(18603/200000)⟩⟩, .regular ⟨.polynomial 13,[17, 5, 26],⟨areaIndex (1,4,8),false,(120779/200000)⟩⟩,
   .regular ⟨.polynomial 14,[43, 1, 26],⟨areaIndex (1,4,8),true,(55803/200000)⟩⟩, .regular ⟨.polynomial 15,[17, 6, 28],⟨areaIndex (2,4,8),false,(607539/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 37, 28],⟨areaIndex (2,4,8),true,(72161/250000)⟩⟩, .regular ⟨.polynomial 17,[11, 33, 30],⟨areaIndex (3,4,5),true,(72413/250000)⟩⟩,
   .support 18 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [38, 2] ⟨areaIndex (2,4,9),true,(113307/1000000)⟩, .regular ⟨.polynomial 19,[60],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,5),false,(177587/250000)⟩⟩, .regular ⟨.polynomial 21,[44],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[29, 35, 60, 61, 28, 27],⟨areaIndex (0,8,9),false,(154929/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 33, 60, 11, 66, 17, 41],⟨areaIndex (3,4,7),true,(116609/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(116609/1000000)⟩, ⟨areaIndex (0,8,9),false,(154929/200000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(177587/250000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(113307/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(72413/250000)⟩, ⟨areaIndex (2,4,8),true,(72161/250000)⟩, ⟨areaIndex (2,4,8),false,(607539/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(55803/200000)⟩, ⟨areaIndex (1,4,8),false,(120779/200000)⟩, ⟨areaIndex (1,7,8),true,(18603/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[28, 38, 13, 53, 60, 50, 49],⟨areaIndex (2,3,7),true,(33121/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[29, 38, 17, 10, 22, 27],⟨areaIndex (2,5,8),false,(49957/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[12, 38, 13, 55, 59, 7, 46],⟨areaIndex (2,7,9),true,(124771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[29, 41, 17, 22, 51, 45, 23],⟨areaIndex (3,7,9),true,(97457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[30, 41, 19, 11, 54, 10],⟨areaIndex (3,4,8),true,(107329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[13, 41, 50, 24, 9, 70, 67],⟨areaIndex (0,5,7),true,(18743/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[14, 42, 51, 25, 27, 60, 22],⟨areaIndex (1,5,7),true,(201657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[32, 44, 47, 2, 76, 75, 11],⟨areaIndex (0,2,8),true,(153983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, true⟩,[33, 45, 48, 3, 64, 36],⟨areaIndex (1,4,8),false,(286403/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[34, 46, 49, 4, 11, 12],⟨areaIndex (2,3,8),false,(66253/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[35, 47, 50, 5, 60, 36],⟨areaIndex (2,4,8),false,(115439/200000)⟩⟩, .regular ⟨.polynomial 22,[77, 75, 11],⟨areaIndex (0,3,4),true,(302609/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(302609/1000000)⟩, ⟨areaIndex (2,4,8),false,(115439/200000)⟩, ⟨areaIndex (2,3,8),false,(66253/125000)⟩,
   ⟨areaIndex (1,4,8),false,(286403/500000)⟩, ⟨areaIndex (0,2,8),true,(153983/500000)⟩, ⟨areaIndex (1,5,7),true,(201657/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(18743/125000)⟩, ⟨areaIndex (3,4,8),true,(107329/1000000)⟩, ⟨areaIndex (3,7,9),true,(97457/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(124771/1000000)⟩, ⟨areaIndex (2,5,8),false,(49957/100000)⟩, ⟨areaIndex (2,3,7),true,(33121/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[78, 6, 53],⟨areaIndex (0,3,5),true,(41993/125000)⟩⟩, .regular ⟨.polynomial 24,[12, 58, 52],⟨areaIndex (2,3,8),true,(79621/250000)⟩⟩,
   .regular ⟨.polynomial 25,[59, 11, 48],⟨areaIndex (2,8,9),true,(310771/1000000)⟩⟩, .regular ⟨.polynomial 26,[10, 55, 52],⟨areaIndex (3,4,5),true,(293329/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[87, 63, 20, 75, 48],⟨areaIndex (1,2,5),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 28,[77, 64, 0, 67, 20],⟨areaIndex (1,2,4),true,(107971/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[68, 3, 66, 25, 8],⟨areaIndex (2,4,9),true,(120081/1000000)⟩⟩, .regular ⟨.polynomial 30,[88, 61, 7, 67, 21],⟨areaIndex (0,3,9),true,(34701/200000)⟩⟩,
   .regular ⟨.polynomial 3,[69, 62, 68, 4, 22],⟨areaIndex (3,5,9),true,(54587/250000)⟩⟩, .regular ⟨.polynomial 4,[3, 59, 74, 68, 49],⟨areaIndex (2,4,7),true,(53691/500000)⟩⟩,
   .regular ⟨.polynomial 31,[69, 64, 3, 6, 46],⟨areaIndex (2,3,4),true,(59673/500000)⟩⟩, .regular ⟨.polynomial 32,[10, 60, 88, 63, 48],⟨areaIndex (0,5,8),true,(99479/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(99479/1000000)⟩, ⟨areaIndex (2,3,4),true,(59673/500000)⟩, ⟨areaIndex (2,4,7),true,(53691/500000)⟩,
   ⟨areaIndex (3,5,9),true,(54587/250000)⟩, ⟨areaIndex (0,3,9),true,(34701/200000)⟩, ⟨areaIndex (2,4,9),true,(120081/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(107971/1000000)⟩, ⟨areaIndex (1,2,5),true,(25661/250000)⟩, ⟨areaIndex (3,4,5),true,(293329/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(310771/1000000)⟩, ⟨areaIndex (2,3,8),true,(79621/250000)⟩, ⟨areaIndex (0,3,5),true,(41993/125000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[10, 61, 31, 64, 22],⟨areaIndex (3,4,8),true,(113023/1000000)⟩⟩, .regular ⟨.polynomial 9,[60, 7, 70, 79, 40, 78, 16],⟨areaIndex (2,5,7),true,(159599/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[92, 11, 22, 18, 6, 71, 16],⟨areaIndex (0,7,9),true,(141599/1000000)⟩⟩, .regular ⟨.polynomial 35,[96, 62, 14, 72, 31, 66, 30],⟨areaIndex (0,7,8),true,(115633/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[10, 63, 82, 73, 11, 64, 54],⟨areaIndex (1,7,8),true,(9543/100000)⟩⟩, .regular ⟨.polynomial 36,[92, 5, 66],⟨areaIndex (0,4,5),true,(285479/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 75, 66],⟨areaIndex (2,4,8),true,(146691/500000)⟩⟩, .regular ⟨.polynomial 17,[6, 71, 68],⟨areaIndex (3,4,5),true,(299023/1000000)⟩⟩,
   .support 18 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [17, 21] ⟨areaIndex (2,4,9),true,(33857/250000)⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (0,2,5),true,(285479/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,5),false,(700977/1000000)⟩⟩, .regular ⟨.polynomial 21,[12],⟨areaIndex (2,4,5),false,(440327/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(440327/500000)⟩, ⟨areaIndex (2,3,5),false,(700977/1000000)⟩, ⟨areaIndex (0,2,5),true,(285479/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(33857/250000)⟩, ⟨areaIndex (3,4,5),true,(299023/1000000)⟩, ⟨areaIndex (2,4,8),true,(146691/500000)⟩,
   ⟨areaIndex (0,4,5),true,(285479/1000000)⟩, ⟨areaIndex (1,7,8),true,(9543/100000)⟩, ⟨areaIndex (0,7,8),true,(115633/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(141599/1000000)⟩, ⟨areaIndex (2,5,7),true,(159599/1000000)⟩, ⟨areaIndex (3,4,8),true,(113023/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[37, 70, 9, 8, 24, 11, 78],⟨areaIndex (3,4,7),true,(3807/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[65, 75, 30, 90, 97, 14, 86],⟨areaIndex (2,3,7),true,(134061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[29, 74, 9, 91, 95, 5, 23],⟨areaIndex (2,7,9),true,(5417/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[29, 78, 84, 1, 5, 26, 15],⟨areaIndex (0,5,7),true,(86803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[4, 78, 14, 18, 88, 82, 19],⟨areaIndex (3,7,9),true,(27071/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[5, 78, 56, 10, 5],⟨areaIndex (2,5,8),false,(7723/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[31, 78, 87, 20, 25, 96, 58],⟨areaIndex (1,5,7),true,(53297/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[68, 80, 83, 18, 112, 111, 9],⟨areaIndex (0,2,8),true,(154673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[69, 81, 84, 19, 31, 14],⟨areaIndex (0,5,8),true,(100527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[70, 82, 85, 20, 47, 10],⟨areaIndex (2,3,8),false,(104737/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[71, 83, 86, 21, 23, 10],⟨areaIndex (2,4,8),false,(576421/1000000)⟩⟩, .regular ⟨.polynomial 37,[18, 82],⟨areaIndex (1,4,5),true,(8691/12500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(8691/12500)⟩, ⟨areaIndex (2,4,8),false,(576421/1000000)⟩, ⟨areaIndex (2,3,8),false,(104737/200000)⟩,
   ⟨areaIndex (0,5,8),true,(100527/1000000)⟩, ⟨areaIndex (0,2,8),true,(154673/500000)⟩, ⟨areaIndex (1,5,7),true,(53297/250000)⟩,
   ⟨areaIndex (2,5,8),false,(7723/15625)⟩, ⟨areaIndex (3,7,9),true,(27071/250000)⟩, ⟨areaIndex (0,5,7),true,(86803/500000)⟩,
   ⟨areaIndex (2,7,9),true,(5417/40000)⟩, ⟨areaIndex (2,3,7),true,(134061/1000000)⟩, ⟨areaIndex (3,4,7),true,(3807/31250)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 22,[114, 112, 11],⟨areaIndex (0,3,4),true,(19239/62500)⟩⟩, .regular ⟨.polynomial 23,[115, 9, 90],⟨areaIndex (0,3,5),true,(179803/500000)⟩⟩,
   .regular ⟨.polynomial 38,[113, 5, 87],⟨areaIndex (0,4,5),true,(286527/1000000)⟩⟩, .regular ⟨.polynomial 24,[13, 96, 90],⟨areaIndex (2,3,8),true,(320061/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[97, 13, 86],⟨areaIndex (2,8,9),true,(12857/40000)⟩⟩, .regular ⟨.polynomial 27,[124, 100, 19, 35, 85],⟨areaIndex (1,2,5),true,(4327/40000)⟩⟩,
   .regular ⟨.polynomial 28,[114, 101, 0, 31, 19],⟨areaIndex (1,2,4),true,(110491/1000000)⟩⟩, .regular ⟨.polynomial 30,[124, 97, 6, 103, 57],⟨areaIndex (0,3,9),true,(17509/100000)⟩⟩,
   .regular ⟨.polynomial 3,[105, 98, 104, 24, 58],⟨areaIndex (3,5,9),true,(220079/1000000)⟩⟩, .regular ⟨.polynomial 4,[2, 95, 110, 104, 85],⟨areaIndex (2,4,7),true,(108179/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[105, 100, 25, 26, 82],⟨areaIndex (2,3,4),true,(62827/500000)⟩⟩, .regular ⟨.polynomial 32,[9, 96, 8, 99, 84],⟨areaIndex (0,5,8),true,(26131/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(26131/250000)⟩, ⟨areaIndex (2,3,4),true,(62827/500000)⟩, ⟨areaIndex (2,4,7),true,(108179/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(220079/1000000)⟩, ⟨areaIndex (0,3,9),true,(17509/100000)⟩, ⟨areaIndex (1,2,4),true,(110491/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(4327/40000)⟩, ⟨areaIndex (2,8,9),true,(12857/40000)⟩, ⟨areaIndex (2,3,8),true,(320061/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(286527/1000000)⟩, ⟨areaIndex (0,3,5),true,(179803/500000)⟩, ⟨areaIndex (0,3,4),true,(19239/62500)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 7,[115, 97, 12, 100, 85],⟨areaIndex (1,5,8),true,(184889/1000000)⟩⟩, .regular ⟨.polynomial 33,[9, 98, 30, 101, 19],⟨areaIndex (3,4,8),true,(57711/500000)⟩⟩,
   .regular ⟨.polynomial 9,[97, 7, 107, 14, 77, 115, 53],⟨areaIndex (2,5,7),true,(20027/125000)⟩⟩, .regular ⟨.polynomial 34,[129, 10, 22, 19, 7, 108, 17],⟨areaIndex (0,7,9),true,(152139/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[133, 99, 14, 109, 30, 103, 29],⟨areaIndex (0,7,8),true,(121177/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 100, 17, 110, 11, 101, 29],⟨areaIndex (1,7,8),true,(19303/200000)⟩⟩,
   .regular ⟨.polynomial 36,[129, 6, 103],⟨areaIndex (0,4,5),true,(72631/250000)⟩⟩, .regular ⟨.polynomial 16,[9, 112, 103],⟨areaIndex (2,4,8),true,(294179/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 108, 105],⟨areaIndex (3,4,5),true,(150711/500000)⟩⟩, .support 18 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [16, 22] ⟨areaIndex (2,4,9),true,(70157/500000)⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (0,2,5),true,(72631/250000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,5),false,(349289/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(349289/500000)⟩, ⟨areaIndex (0,2,5),true,(72631/250000)⟩, ⟨areaIndex (2,4,9),true,(70157/500000)⟩,
   ⟨areaIndex (3,4,5),true,(150711/500000)⟩, ⟨areaIndex (2,4,8),true,(294179/1000000)⟩, ⟨areaIndex (0,4,5),true,(72631/250000)⟩,
   ⟨areaIndex (1,7,8),true,(19303/200000)⟩, ⟨areaIndex (0,7,8),true,(121177/1000000)⟩, ⟨areaIndex (0,7,9),true,(152139/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(20027/125000)⟩, ⟨areaIndex (3,4,8),true,(57711/500000)⟩, ⟨areaIndex (1,5,8),true,(184889/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 21,[13],⟨areaIndex (2,4,5),false,(437173/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[74, 107, 9, 8, 24, 11, 115],⟨areaIndex (3,4,7),true,(61597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[102, 112, 31, 127, 134, 15, 123],⟨areaIndex (2,3,7),true,(135931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[66, 111, 9, 128, 132, 5, 22],⟨areaIndex (2,7,9),true,(69029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[30, 115, 121, 1, 5, 26, 16],⟨areaIndex (0,5,7),true,(91427/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[4, 115, 14, 19, 125, 119, 20],⟨areaIndex (3,7,9),true,(54361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[5, 115, 93, 10, 5],⟨areaIndex (2,5,8),false,(487167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[32, 115, 124, 21, 25, 31, 18],⟨areaIndex (1,5,7),true,(43459/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[105, 117, 120, 18, 149, 148, 9],⟨areaIndex (0,2,8),true,(31043/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[106, 118, 121, 19, 31, 14],⟨areaIndex (0,5,8),true,(105171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[107, 119, 122, 20, 84, 10],⟨areaIndex (2,3,8),false,(261031/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[108, 120, 123, 21, 24, 10],⟨areaIndex (2,4,8),false,(285567/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(285567/500000)⟩, ⟨areaIndex (2,3,8),false,(261031/500000)⟩, ⟨areaIndex (0,5,8),true,(105171/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(31043/100000)⟩, ⟨areaIndex (1,5,7),true,(43459/200000)⟩, ⟨areaIndex (2,5,8),false,(487167/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(54361/500000)⟩, ⟨areaIndex (0,5,7),true,(91427/500000)⟩, ⟨areaIndex (2,7,9),true,(69029/500000)⟩,
   ⟨areaIndex (2,3,7),true,(135931/1000000)⟩, ⟨areaIndex (3,4,7),true,(61597/500000)⟩, ⟨areaIndex (2,4,5),false,(437173/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 37,[18, 119],⟨areaIndex (1,4,5),true,(139273/200000)⟩⟩, .regular ⟨.polynomial 22,[151, 149, 11],⟨areaIndex (0,3,4),true,(154597/500000)⟩⟩,
   .regular ⟨.polynomial 23,[152, 9, 127],⟨areaIndex (0,3,5),true,(184427/500000)⟩⟩, .regular ⟨.polynomial 38,[150, 5, 124],⟨areaIndex (0,4,5),true,(291171/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[13, 133, 127],⟨areaIndex (2,3,8),true,(321931/1000000)⟩⟩, .regular ⟨.polynomial 25,[134, 13, 123],⟨areaIndex (2,8,9),true,(162029/500000)⟩⟩,
   .regular ⟨.polynomial 27,[161, 137, 19, 35, 122],⟨areaIndex (1,2,5),true,(13703/125000)⟩⟩, .regular ⟨.polynomial 28,[151, 138, 0, 32, 19],⟨areaIndex (1,2,4),true,(28027/250000)⟩⟩,
   .regular ⟨.polynomial 30,[161, 134, 6, 140, 94],⟨areaIndex (0,3,9),true,(87753/500000)⟩⟩, .regular ⟨.polynomial 3,[142, 135, 141, 24, 95],⟨areaIndex (3,5,9),true,(27601/125000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 132, 147, 141, 122],⟨areaIndex (2,4,7),true,(108691/1000000)⟩⟩, .regular ⟨.polynomial 31,[142, 137, 25, 26, 119],⟨areaIndex (2,3,4),true,(25561/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(25561/200000)⟩, ⟨areaIndex (2,4,7),true,(108691/1000000)⟩, ⟨areaIndex (3,5,9),true,(27601/125000)⟩,
   ⟨areaIndex (0,3,9),true,(87753/500000)⟩, ⟨areaIndex (1,2,4),true,(28027/250000)⟩, ⟨areaIndex (1,2,5),true,(13703/125000)⟩,
   ⟨areaIndex (2,8,9),true,(162029/500000)⟩, ⟨areaIndex (2,3,8),true,(321931/1000000)⟩, ⟨areaIndex (0,4,5),true,(291171/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(184427/500000)⟩, ⟨areaIndex (0,3,4),true,(154597/500000)⟩, ⟨areaIndex (1,4,5),true,(139273/200000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 32,[9, 133, 8, 136, 121],⟨areaIndex (0,5,8),true,(26693/250000)⟩⟩, .regular ⟨.polynomial 7,[152, 134, 12, 137, 122],⟨areaIndex (1,5,8),true,(23133/125000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 135, 30, 138, 19],⟨areaIndex (3,4,8),true,(23523/200000)⟩⟩, .regular ⟨.polynomial 9,[134, 7, 144, 14, 114, 152, 90],⟨areaIndex (2,5,7),true,(32131/200000)⟩⟩,
   .regular ⟨.polynomial 34,[166, 10, 22, 19, 7, 145, 17],⟨areaIndex (0,7,9),true,(3841/25000)⟩⟩, .regular ⟨.polynomial 39,[6, 141, 146, 32, 33, 142, 29],⟨areaIndex (4,7,8),true,(293/3125)⟩⟩,
   .regular ⟨.polynomial 35,[171, 137, 15, 147, 31, 141, 30],⟨areaIndex (0,7,8),true,(15437/125000)⟩⟩, .regular ⟨.polynomial 12,[11, 138, 18, 148, 12, 1, 30],⟨areaIndex (1,7,8),true,(24437/250000)⟩⟩,
   .regular ⟨.polynomial 36,[167, 7, 141],⟨areaIndex (0,4,5),true,(73193/250000)⟩⟩, .regular ⟨.polynomial 16,[10, 150, 3],⟨areaIndex (2,4,8),true,(295451/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 146, 143],⟨areaIndex (3,4,5),true,(60723/200000)⟩⟩, .regular ⟨.polynomial 40,[144, 5, 142],⟨areaIndex (4,5,7),true,(3497/12500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(3497/12500)⟩, ⟨areaIndex (3,4,5),true,(60723/200000)⟩, ⟨areaIndex (2,4,8),true,(295451/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(73193/250000)⟩, ⟨areaIndex (1,7,8),true,(24437/250000)⟩, ⟨areaIndex (0,7,8),true,(15437/125000)⟩,
   ⟨areaIndex (4,7,8),true,(293/3125)⟩, ⟨areaIndex (0,7,9),true,(3841/25000)⟩, ⟨areaIndex (2,5,7),true,(32131/200000)⟩,
   ⟨areaIndex (3,4,8),true,(23523/200000)⟩, ⟨areaIndex (1,5,8),true,(23133/125000)⟩, ⟨areaIndex (0,5,8),true,(26693/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.support 18 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [18, 24] ⟨areaIndex (2,4,9),true,(71569/500000)⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (0,2,5),true,(73193/250000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,5),false,(139277/200000)⟩⟩, .regular ⟨.polynomial 21,[15],⟨areaIndex (2,4,5),false,(174439/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[113, 146, 11, 9, 26, 13, 154],⟨areaIndex (3,4,7),true,(123837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[141, 5, 33, 166, 173, 17, 162],⟨areaIndex (2,3,7),true,(68307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[142, 6, 34, 167, 22, 161],⟨areaIndex (2,4,7),true,(27197/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[106, 13, 11, 168, 172, 6, 25],⟨areaIndex (2,7,9),true,(13907/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[33, 155, 161, 2, 6, 29, 19],⟨areaIndex (0,5,7),true,(186593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 9, 17, 2, 165, 159, 23],⟨areaIndex (3,7,9),true,(108941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[6, 155, 133, 12, 6],⟨areaIndex (2,5,8),false,(15117/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[35, 17, 164, 4, 28, 34, 21],⟨areaIndex (1,5,7),true,(109767/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(109767/500000)⟩, ⟨areaIndex (2,5,8),false,(15117/31250)⟩, ⟨areaIndex (3,7,9),true,(108941/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(186593/1000000)⟩, ⟨areaIndex (2,7,9),true,(13907/100000)⟩, ⟨areaIndex (2,4,7),true,(27197/250000)⟩,
   ⟨areaIndex (2,3,7),true,(68307/500000)⟩, ⟨areaIndex (3,4,7),true,(123837/1000000)⟩, ⟨areaIndex (2,4,5),false,(174439/200000)⟩,
   ⟨areaIndex (2,3,5),false,(139277/200000)⟩, ⟨areaIndex (0,2,5),true,(73193/250000)⟩, ⟨areaIndex (2,4,9),true,(71569/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[145, 157, 160, 21, 189, 188, 10],⟨areaIndex (0,2,8),true,(12439/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[146, 158, 161, 22, 34, 16],⟨areaIndex (0,5,8),true,(107031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[147, 159, 162, 23, 124, 11],⟨areaIndex (2,3,8),false,(520579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[148, 160, 163, 24, 27, 11],⟨areaIndex (2,4,8),false,(569331/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[20, 159],⟨areaIndex (1,4,5),true,(348799/500000)⟩⟩, .regular ⟨.polynomial 22,[191, 189, 12],⟨areaIndex (0,3,4),true,(309837/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[192, 9, 167],⟨areaIndex (0,3,5),true,(372593/1000000)⟩⟩, .regular ⟨.polynomial 38,[190, 5, 164],⟨areaIndex (0,4,5),true,(293031/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 173, 167],⟨areaIndex (2,3,8),true,(161307/500000)⟩⟩, .regular ⟨.polynomial 41,[14, 174, 27],⟨areaIndex (2,4,8),true,(73887/250000)⟩⟩,
   .regular ⟨.polynomial 25,[175, 14, 164],⟨areaIndex (2,8,9),true,(32507/100000)⟩⟩, .regular ⟨.polynomial 27,[202, 178, 21, 39, 163],⟨areaIndex (1,2,5),true,(110443/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(110443/1000000)⟩, ⟨areaIndex (2,8,9),true,(32507/100000)⟩, ⟨areaIndex (2,4,8),true,(73887/250000)⟩,
   ⟨areaIndex (2,3,8),true,(161307/500000)⟩, ⟨areaIndex (0,4,5),true,(293031/1000000)⟩, ⟨areaIndex (0,3,5),true,(372593/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(309837/1000000)⟩, ⟨areaIndex (1,4,5),true,(348799/500000)⟩, ⟨areaIndex (2,4,8),false,(569331/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(520579/1000000)⟩, ⟨areaIndex (0,5,8),true,(107031/1000000)⟩, ⟨areaIndex (0,2,8),true,(12439/40000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 28,[192, 179, 0, 36, 21],⟨areaIndex (1,2,4),true,(2259/20000)⟩⟩, .regular ⟨.polynomial 30,[202, 175, 7, 181, 135],⟨areaIndex (0,3,9),true,(87851/500000)⟩⟩,
   .regular ⟨.polynomial 3,[183, 176, 182, 27, 136],⟨areaIndex (3,5,9),true,(110737/500000)⟩⟩, .regular ⟨.polynomial 4,[2, 27, 188, 182, 163],⟨areaIndex (2,4,7),true,(21811/200000)⟩⟩,
   .regular ⟨.polynomial 31,[183, 178, 27, 29, 160],⟨areaIndex (2,3,4),true,(64599/500000)⟩⟩, .regular ⟨.polynomial 32,[10, 174, 9, 177, 162],⟨areaIndex (0,5,8),true,(107677/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[193, 175, 13, 178, 163],⟨areaIndex (1,5,8),true,(11579/62500)⟩⟩, .regular ⟨.polynomial 33,[10, 176, 9, 179, 20],⟨areaIndex (3,4,8),true,(118841/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[175, 7, 185, 15, 155, 193, 131],⟨areaIndex (2,5,7),true,(5031/31250)⟩⟩, .regular ⟨.polynomial 34,[207, 10, 23, 20, 7, 186, 18],⟨areaIndex (0,7,9),true,(77269/500000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 182, 187, 35, 12, 183, 31],⟨areaIndex (4,7,8),true,(4729/50000)⟩⟩, .regular ⟨.polynomial 35,[212, 178, 16, 188, 33, 182, 32],⟨areaIndex (0,7,8),true,(24937/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(24937/200000)⟩, ⟨areaIndex (4,7,8),true,(4729/50000)⟩, ⟨areaIndex (0,7,9),true,(77269/500000)⟩,
   ⟨areaIndex (2,5,7),true,(5031/31250)⟩, ⟨areaIndex (3,4,8),true,(118841/1000000)⟩, ⟨areaIndex (1,5,8),true,(11579/62500)⟩,
   ⟨areaIndex (0,5,8),true,(107677/1000000)⟩, ⟨areaIndex (2,3,4),true,(64599/500000)⟩, ⟨areaIndex (2,4,7),true,(21811/200000)⟩,
   ⟨areaIndex (3,5,9),true,(110737/500000)⟩, ⟨areaIndex (0,3,9),true,(87851/500000)⟩, ⟨areaIndex (1,2,4),true,(2259/20000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 12,[11, 179, 19, 189, 12, 1, 32],⟨areaIndex (1,7,8),true,(98403/1000000)⟩⟩, .regular ⟨.polynomial 36,[208, 7, 182],⟨areaIndex (0,4,5),true,(293677/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 191, 3],⟨areaIndex (2,4,8),true,(59327/200000)⟩⟩, .regular ⟨.polynomial 17,[7, 187, 184],⟨areaIndex (3,4,5),true,(304841/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[185, 5, 183],⟨areaIndex (4,5,7),true,(14029/50000)⟩⟩, .support 18 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [18, 25] ⟨areaIndex (2,4,9),true,(72079/500000)⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (0,2,5),true,(293677/1000000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,5),false,(695159/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[15],⟨areaIndex (2,4,5),false,(435401/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[154, 187, 11, 9, 27, 13, 195],⟨areaIndex (3,4,7),true,(124187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[182, 5, 34, 207, 214, 17, 203],⟨areaIndex (2,3,7),true,(137049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[183, 6, 35, 208, 22, 202],⟨areaIndex (2,4,7),true,(2729/25000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(2729/25000)⟩, ⟨areaIndex (2,3,7),true,(137049/1000000)⟩, ⟨areaIndex (3,4,7),true,(124187/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(435401/500000)⟩, ⟨areaIndex (2,3,5),false,(695159/1000000)⟩, ⟨areaIndex (0,2,5),true,(293677/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(72079/500000)⟩, ⟨areaIndex (4,5,7),true,(14029/50000)⟩, ⟨areaIndex (3,4,5),true,(304841/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(59327/200000)⟩, ⟨areaIndex (0,4,5),true,(293677/1000000)⟩, ⟨areaIndex (1,7,8),true,(98403/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[147, 13, 11, 209, 213, 6, 25],⟨areaIndex (2,7,9),true,(139467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[34, 196, 202, 2, 6, 30, 19],⟨areaIndex (0,5,7),true,(188231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 9, 17, 2, 206, 200, 23],⟨areaIndex (3,7,9),true,(6819/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[6, 196, 174, 12, 6],⟨areaIndex (2,5,8),false,(481167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[36, 17, 205, 4, 28, 35, 21],⟨areaIndex (1,5,7),true,(2207/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[186, 198, 201, 21, 230, 229, 10],⟨areaIndex (0,2,8),true,(155607/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[187, 199, 202, 22, 35, 16],⟨areaIndex (0,5,8),true,(53891/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[188, 200, 203, 23, 165, 11],⟨areaIndex (2,3,8),false,(2079/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[189, 201, 204, 24, 27, 11],⟨areaIndex (2,4,8),false,(568163/1000000)⟩⟩, .regular ⟨.polynomial 37,[20, 200],⟨areaIndex (1,4,5),true,(698253/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[232, 230, 12],⟨areaIndex (0,3,4),true,(310187/1000000)⟩⟩, .regular ⟨.polynomial 23,[233, 9, 208],⟨areaIndex (0,3,5),true,(374231/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(374231/1000000)⟩, ⟨areaIndex (0,3,4),true,(310187/1000000)⟩, ⟨areaIndex (1,4,5),true,(698253/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(568163/1000000)⟩, ⟨areaIndex (2,3,8),false,(2079/4000)⟩, ⟨areaIndex (0,5,8),true,(53891/500000)⟩,
   ⟨areaIndex (0,2,8),true,(155607/500000)⟩, ⟨areaIndex (1,5,7),true,(2207/10000)⟩, ⟨areaIndex (2,5,8),false,(481167/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(6819/62500)⟩, ⟨areaIndex (0,5,7),true,(188231/1000000)⟩, ⟨areaIndex (2,7,9),true,(139467/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 38,[231, 5, 205],⟨areaIndex (0,4,5),true,(146891/500000)⟩⟩, .regular ⟨.polynomial 24,[14, 214, 208],⟨areaIndex (2,3,8),true,(323049/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 215, 27],⟨areaIndex (2,4,8),true,(14837/50000)⟩⟩, .regular ⟨.polynomial 25,[216, 14, 205],⟨areaIndex (2,8,9),true,(325467/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[243, 219, 21, 39, 204],⟨areaIndex (1,2,5),true,(55419/500000)⟩⟩, .regular ⟨.polynomial 28,[233, 220, 0, 36, 21],⟨areaIndex (1,2,4),true,(28361/250000)⟩⟩,
   .regular ⟨.polynomial 30,[243, 216, 7, 222, 176],⟨areaIndex (0,3,9),true,(2747/15625)⟩⟩, .regular ⟨.polynomial 3,[224, 217, 223, 27, 177],⟨areaIndex (3,5,9),true,(221847/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 27, 229, 223, 204],⟨areaIndex (2,4,7),true,(109317/1000000)⟩⟩, .regular ⟨.polynomial 31,[224, 219, 27, 29, 201],⟨areaIndex (2,3,4),true,(6489/50000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 215, 9, 218, 203],⟨areaIndex (0,5,8),true,(3377/31250)⟩⟩, .regular ⟨.polynomial 7,[234, 216, 13, 219, 204],⟨areaIndex (1,5,8),true,(18537/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(18537/100000)⟩, ⟨areaIndex (0,5,8),true,(3377/31250)⟩, ⟨areaIndex (2,3,4),true,(6489/50000)⟩,
   ⟨areaIndex (2,4,7),true,(109317/1000000)⟩, ⟨areaIndex (3,5,9),true,(221847/1000000)⟩, ⟨areaIndex (0,3,9),true,(2747/15625)⟩,
   ⟨areaIndex (1,2,4),true,(28361/250000)⟩, ⟨areaIndex (1,2,5),true,(55419/500000)⟩, ⟨areaIndex (2,8,9),true,(325467/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(14837/50000)⟩, ⟨areaIndex (2,3,8),true,(323049/1000000)⟩, ⟨areaIndex (0,4,5),true,(146891/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 33,[10, 217, 9, 220, 20],⟨areaIndex (3,4,8),true,(7487/62500)⟩⟩, .regular ⟨.polynomial 9,[216, 7, 226, 15, 196, 234, 172],⟨areaIndex (2,5,7),true,(161179/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[248, 10, 23, 20, 7, 227, 18],⟨areaIndex (0,7,9),true,(155023/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 223, 228, 35, 12, 224, 31],⟨areaIndex (4,7,8),true,(19021/200000)⟩⟩,
   .regular ⟨.polynomial 35,[253, 219, 16, 229, 33, 223, 32],⟨areaIndex (0,7,8),true,(25049/200000)⟩⟩, .regular ⟨.polynomial 12,[11, 220, 19, 230, 12, 1, 32],⟨areaIndex (1,7,8),true,(12349/125000)⟩⟩,
   .regular ⟨.polynomial 36,[249, 7, 223],⟨areaIndex (0,4,5),true,(18379/62500)⟩⟩, .regular ⟨.polynomial 16,[10, 232, 3],⟨areaIndex (2,4,8),true,(148711/500000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 228, 225],⟨areaIndex (3,4,5),true,(4778/15625)⟩⟩, .regular ⟨.polynomial 40,[226, 5, 224],⟨areaIndex (4,5,7),true,(56221/200000)⟩⟩,
   .support 18 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [18, 25] ⟨areaIndex (2,4,9),true,(72353/500000)⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (0,2,5),true,(18379/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(18379/62500)⟩, ⟨areaIndex (2,4,9),true,(72353/500000)⟩, ⟨areaIndex (4,5,7),true,(56221/200000)⟩,
   ⟨areaIndex (3,4,5),true,(4778/15625)⟩, ⟨areaIndex (2,4,8),true,(148711/500000)⟩, ⟨areaIndex (0,4,5),true,(18379/62500)⟩,
   ⟨areaIndex (1,7,8),true,(12349/125000)⟩, ⟨areaIndex (0,7,8),true,(25049/200000)⟩, ⟨areaIndex (4,7,8),true,(19021/200000)⟩,
   ⟨areaIndex (0,7,9),true,(155023/1000000)⟩, ⟨areaIndex (2,5,7),true,(161179/1000000)⟩, ⟨areaIndex (3,4,8),true,(7487/62500)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,5),false,(10847/15625)⟩⟩, .regular ⟨.polynomial 21,[15],⟨areaIndex (2,4,5),false,(43511/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[195, 228, 11, 9, 27, 13, 236],⟨areaIndex (3,4,7),true,(31109/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[223, 5, 34, 248, 255, 17, 244],⟨areaIndex (2,3,7),true,(68621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[224, 6, 35, 249, 22, 243],⟨areaIndex (2,4,7),true,(21877/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[188, 13, 11, 250, 254, 6, 25],⟨areaIndex (2,7,9),true,(6983/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[34, 237, 243, 2, 6, 30, 19],⟨areaIndex (0,5,7),true,(188971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 9, 17, 2, 247, 241, 23],⟨areaIndex (3,7,9),true,(21839/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[6, 237, 215, 12, 6],⟨areaIndex (2,5,8),false,(239899/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[36, 17, 246, 4, 28, 35, 21],⟨areaIndex (1,5,7),true,(110669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[227, 239, 242, 21, 271, 270, 10],⟨areaIndex (0,2,8),true,(311337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[228, 240, 243, 22, 35, 16],⟨areaIndex (0,5,8),true,(108109/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(108109/1000000)⟩, ⟨areaIndex (0,2,8),true,(311337/1000000)⟩, ⟨areaIndex (1,5,7),true,(110669/500000)⟩,
   ⟨areaIndex (2,5,8),false,(239899/500000)⟩, ⟨areaIndex (3,7,9),true,(21839/200000)⟩, ⟨areaIndex (0,5,7),true,(188971/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(6983/50000)⟩, ⟨areaIndex (2,4,7),true,(21877/200000)⟩, ⟨areaIndex (2,3,7),true,(68621/500000)⟩,
   ⟨areaIndex (3,4,7),true,(31109/250000)⟩, ⟨areaIndex (2,4,5),false,(43511/50000)⟩, ⟨areaIndex (2,3,5),false,(10847/15625)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[229, 241, 244, 23, 206, 11],⟨areaIndex (2,3,8),false,(259553/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[230, 242, 245, 24, 27, 11],⟨areaIndex (2,4,8),false,(22707/40000)⟩⟩,
   .regular ⟨.polynomial 37,[20, 241],⟨areaIndex (1,4,5),true,(349321/500000)⟩⟩, .regular ⟨.polynomial 22,[273, 271, 12],⟨areaIndex (0,3,4),true,(77609/250000)⟩⟩,
   .regular ⟨.polynomial 23,[274, 9, 249],⟨areaIndex (0,3,5),true,(374971/1000000)⟩⟩, .regular ⟨.polynomial 38,[272, 5, 246],⟨areaIndex (0,4,5),true,(294109/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 255, 249],⟨areaIndex (2,3,8),true,(161621/500000)⟩⟩, .regular ⟨.polynomial 41,[14, 256, 27],⟨areaIndex (2,4,8),true,(29749/100000)⟩⟩,
   .regular ⟨.polynomial 25,[257, 14, 246],⟨areaIndex (2,8,9),true,(16283/50000)⟩⟩, .regular ⟨.polynomial 27,[284, 260, 21, 39, 245],⟨areaIndex (1,2,5),true,(111053/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[274, 261, 0, 36, 21],⟨areaIndex (1,2,4),true,(113733/1000000)⟩⟩, .regular ⟨.polynomial 30,[284, 257, 7, 263, 217],⟨areaIndex (0,3,9),true,(43971/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(43971/250000)⟩, ⟨areaIndex (1,2,4),true,(113733/1000000)⟩, ⟨areaIndex (1,2,5),true,(111053/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(16283/50000)⟩, ⟨areaIndex (2,4,8),true,(29749/100000)⟩, ⟨areaIndex (2,3,8),true,(161621/500000)⟩,
   ⟨areaIndex (0,4,5),true,(294109/1000000)⟩, ⟨areaIndex (0,3,5),true,(374971/1000000)⟩, ⟨areaIndex (0,3,4),true,(77609/250000)⟩,
   ⟨areaIndex (1,4,5),true,(349321/500000)⟩, ⟨areaIndex (2,4,8),false,(22707/40000)⟩, ⟨areaIndex (2,3,8),false,(259553/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 3,[265, 258, 264, 27, 218],⟨areaIndex (3,5,9),true,(27767/125000)⟩⟩, .regular ⟨.polynomial 4,[2, 27, 270, 264, 245],⟨areaIndex (2,4,7),true,(109477/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[265, 260, 27, 29, 242],⟨areaIndex (2,3,4),true,(26029/200000)⟩⟩, .regular ⟨.polynomial 32,[10, 256, 9, 259, 244],⟨areaIndex (0,5,8),true,(27059/250000)⟩⟩,
   .regular ⟨.polynomial 7,[275, 257, 13, 260, 245],⟨areaIndex (1,5,8),true,(23179/125000)⟩⟩, .regular ⟨.polynomial 33,[10, 258, 9, 261, 20],⟨areaIndex (3,4,8),true,(120317/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[257, 7, 267, 15, 237, 275, 213],⟨areaIndex (2,5,7),true,(161289/1000000)⟩⟩, .regular ⟨.polynomial 34,[289, 10, 23, 20, 7, 268, 18],⟨areaIndex (0,7,9),true,(9709/62500)⟩⟩,
   .regular ⟨.polynomial 39,[6, 264, 269, 35, 12, 265, 31],⟨areaIndex (4,7,8),true,(19097/200000)⟩⟩, .regular ⟨.polynomial 35,[294, 260, 16, 270, 33, 264, 32],⟨areaIndex (0,7,8),true,(125567/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 261, 19, 271, 12, 1, 32],⟨areaIndex (1,7,8),true,(99003/1000000)⟩⟩, .regular ⟨.polynomial 36,[290, 7, 264],⟨areaIndex (0,4,5),true,(73559/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(73559/250000)⟩, ⟨areaIndex (1,7,8),true,(99003/1000000)⟩, ⟨areaIndex (0,7,8),true,(125567/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(19097/200000)⟩, ⟨areaIndex (0,7,9),true,(9709/62500)⟩, ⟨areaIndex (2,5,7),true,(161289/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(120317/1000000)⟩, ⟨areaIndex (1,5,8),true,(23179/125000)⟩, ⟨areaIndex (0,5,8),true,(27059/250000)⟩,
   ⟨areaIndex (2,3,4),true,(26029/200000)⟩, ⟨areaIndex (2,4,7),true,(109477/1000000)⟩, ⟨areaIndex (3,5,9),true,(27767/125000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 16,[10, 273, 3],⟨areaIndex (2,4,8),true,(148981/500000)⟩⟩, .regular ⟨.polynomial 17,[7, 269, 266],⟨areaIndex (3,4,5),true,(306317/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[267, 5, 265],⟨areaIndex (4,5,7),true,(56297/200000)⟩⟩, .support 18 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [18, 25] ⟨areaIndex (2,4,9),true,(144947/1000000)⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (0,2,5),true,(73559/250000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,5),false,(693683/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[15],⟨areaIndex (2,4,5),false,(173971/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[236, 269, 11, 9, 27, 13, 277],⟨areaIndex (3,4,7),true,(62291/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[264, 5, 34, 289, 296, 17, 285],⟨areaIndex (2,3,7),true,(137361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[265, 6, 35, 290, 22, 284],⟨areaIndex (2,4,7),true,(54763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[229, 13, 11, 291, 295, 6, 25],⟨areaIndex (2,7,9),true,(17469/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[34, 278, 284, 2, 6, 30, 19],⟨areaIndex (0,5,7),true,(37869/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(37869/200000)⟩, ⟨areaIndex (2,7,9),true,(17469/125000)⟩, ⟨areaIndex (2,4,7),true,(54763/500000)⟩,
   ⟨areaIndex (2,3,7),true,(137361/1000000)⟩, ⟨areaIndex (3,4,7),true,(62291/500000)⟩, ⟨areaIndex (2,4,5),false,(173971/200000)⟩,
   ⟨areaIndex (2,3,5),false,(693683/1000000)⟩, ⟨areaIndex (0,2,5),true,(73559/250000)⟩, ⟨areaIndex (2,4,9),true,(144947/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(56297/200000)⟩, ⟨areaIndex (3,4,5),true,(306317/1000000)⟩, ⟨areaIndex (2,4,8),true,(148981/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 9, 17, 2, 288, 282, 23],⟨areaIndex (3,7,9),true,(109259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[6, 278, 256, 12, 6],⟨areaIndex (2,5,8),false,(478893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[36, 17, 287, 4, 28, 35, 21],⟨areaIndex (1,5,7),true,(44333/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[268, 280, 283, 21, 312, 311, 10],⟨areaIndex (0,2,8),true,(311397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[269, 281, 284, 22, 35, 16],⟨areaIndex (0,5,8),true,(108257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[270, 282, 285, 23, 247, 11],⟨areaIndex (2,3,8),false,(518751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[271, 283, 286, 24, 27, 11],⟨areaIndex (2,4,8),false,(567369/1000000)⟩⟩, .regular ⟨.polynomial 37,[20, 282],⟨areaIndex (1,4,5),true,(698853/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[314, 312, 12],⟨areaIndex (0,3,4),true,(155291/500000)⟩⟩, .regular ⟨.polynomial 23,[315, 9, 290],⟨areaIndex (0,3,5),true,(75069/200000)⟩⟩,
   .regular ⟨.polynomial 38,[313, 5, 287],⟨areaIndex (0,4,5),true,(294257/1000000)⟩⟩, .regular ⟨.polynomial 24,[14, 296, 290],⟨areaIndex (2,3,8),true,(323361/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(323361/1000000)⟩, ⟨areaIndex (0,4,5),true,(294257/1000000)⟩, ⟨areaIndex (0,3,5),true,(75069/200000)⟩,
   ⟨areaIndex (0,3,4),true,(155291/500000)⟩, ⟨areaIndex (1,4,5),true,(698853/1000000)⟩, ⟨areaIndex (2,4,8),false,(567369/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(518751/1000000)⟩, ⟨areaIndex (0,5,8),true,(108257/1000000)⟩, ⟨areaIndex (0,2,8),true,(311397/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(44333/200000)⟩, ⟨areaIndex (2,5,8),false,(478893/1000000)⟩, ⟨areaIndex (3,7,9),true,(109259/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 41,[14, 297, 27],⟨areaIndex (2,4,8),true,(298011/1000000)⟩⟩, .regular ⟨.polynomial 25,[298, 14, 287],⟨areaIndex (2,8,9),true,(40719/125000)⟩⟩,
   .regular ⟨.polynomial 27,[325, 301, 21, 39, 286],⟨areaIndex (1,2,5),true,(111171/1000000)⟩⟩, .regular ⟨.polynomial 28,[315, 302, 0, 36, 21],⟨areaIndex (1,2,4),true,(113899/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[325, 298, 7, 304, 258],⟨areaIndex (0,3,9),true,(21991/125000)⟩⟩, .regular ⟨.polynomial 3,[306, 299, 305, 27, 259],⟨areaIndex (3,5,9),true,(27787/125000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 27, 311, 305, 286],⟨areaIndex (2,4,7),true,(109579/1000000)⟩⟩, .regular ⟨.polynomial 31,[306, 301, 27, 29, 283],⟨areaIndex (2,3,4),true,(32581/250000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 297, 9, 300, 285],⟨areaIndex (0,5,8),true,(108321/1000000)⟩⟩, .regular ⟨.polynomial 7,[316, 298, 13, 301, 286],⟨areaIndex (1,5,8),true,(185467/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 299, 9, 302, 20],⟨areaIndex (3,4,8),true,(120669/1000000)⟩⟩, .regular ⟨.polynomial 9,[298, 7, 308, 15, 278, 316, 254],⟨areaIndex (2,5,7),true,(3227/20000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(3227/20000)⟩, ⟨areaIndex (3,4,8),true,(120669/1000000)⟩, ⟨areaIndex (1,5,8),true,(185467/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(108321/1000000)⟩, ⟨areaIndex (2,3,4),true,(32581/250000)⟩, ⟨areaIndex (2,4,7),true,(109579/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(27787/125000)⟩, ⟨areaIndex (0,3,9),true,(21991/125000)⟩, ⟨areaIndex (1,2,4),true,(113899/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(111171/1000000)⟩, ⟨areaIndex (2,8,9),true,(40719/125000)⟩, ⟨areaIndex (2,4,8),true,(298011/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 34,[330, 10, 23, 20, 7, 309, 18],⟨areaIndex (0,7,9),true,(6221/40000)⟩⟩, .regular ⟨.polynomial 39,[6, 305, 310, 35, 12, 306, 31],⟨areaIndex (4,7,8),true,(95711/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[335, 301, 16, 311, 33, 305, 32],⟨areaIndex (0,7,8),true,(15717/125000)⟩⟩, .regular ⟨.polynomial 12,[11, 302, 19, 312, 12, 1, 32],⟨areaIndex (1,7,8),true,(99127/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[331, 7, 305],⟨areaIndex (0,4,5),true,(294321/1000000)⟩⟩, .regular ⟨.polynomial 16,[10, 314, 3],⟨areaIndex (2,4,8),true,(29829/100000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 310, 307],⟨areaIndex (3,4,5),true,(306669/1000000)⟩⟩, .regular ⟨.polynomial 40,[308, 5, 306],⟨areaIndex (4,5,7),true,(281711/1000000)⟩⟩,
   .support 18 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [18, 25] ⟨areaIndex (2,4,9),true,(29017/200000)⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (0,2,5),true,(294321/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,5),false,(693331/1000000)⟩⟩, .regular ⟨.polynomial 21,[15],⟨areaIndex (2,4,5),false,(217419/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(217419/250000)⟩, ⟨areaIndex (2,3,5),false,(693331/1000000)⟩, ⟨areaIndex (0,2,5),true,(294321/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(29017/200000)⟩, ⟨areaIndex (4,5,7),true,(281711/1000000)⟩, ⟨areaIndex (3,4,5),true,(306669/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(29829/100000)⟩, ⟨areaIndex (0,4,5),true,(294321/1000000)⟩, ⟨areaIndex (1,7,8),true,(99127/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(15717/125000)⟩, ⟨areaIndex (4,7,8),true,(95711/1000000)⟩, ⟨areaIndex (0,7,9),true,(6221/40000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[277, 310, 11, 9, 27, 13, 318],⟨areaIndex (3,4,7),true,(31169/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[305, 5, 34, 330, 337, 17, 326],⟨areaIndex (2,3,7),true,(137419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[306, 6, 35, 331, 22, 325],⟨areaIndex (2,4,7),true,(13701/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[270, 13, 11, 332, 336, 6, 25],⟨areaIndex (2,7,9),true,(69901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[34, 319, 325, 2, 6, 30, 19],⟨areaIndex (0,5,7),true,(189537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 9, 17, 2, 329, 323, 23],⟨areaIndex (3,7,9),true,(21859/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[6, 319, 297, 12, 6],⟨areaIndex (2,5,8),false,(239193/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[36, 17, 328, 4, 28, 35, 21],⟨areaIndex (1,5,7),true,(221853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[309, 321, 324, 21, 353, 352, 10],⟨areaIndex (0,2,8),true,(31143/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[310, 322, 325, 22, 35, 16],⟨areaIndex (0,5,8),true,(108331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[311, 323, 326, 23, 288, 11],⟨areaIndex (2,3,8),false,(518513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[312, 324, 327, 24, 27, 11],⟨areaIndex (2,4,8),false,(567219/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(567219/1000000)⟩, ⟨areaIndex (2,3,8),false,(518513/1000000)⟩, ⟨areaIndex (0,5,8),true,(108331/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(31143/100000)⟩, ⟨areaIndex (1,5,7),true,(221853/1000000)⟩, ⟨areaIndex (2,5,8),false,(239193/500000)⟩,
   ⟨areaIndex (3,7,9),true,(21859/200000)⟩, ⟨areaIndex (0,5,7),true,(189537/1000000)⟩, ⟨areaIndex (2,7,9),true,(69901/500000)⟩,
   ⟨areaIndex (2,4,7),true,(13701/125000)⟩, ⟨areaIndex (2,3,7),true,(137419/1000000)⟩, ⟨areaIndex (3,4,7),true,(31169/250000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 37,[20, 323],⟨areaIndex (1,4,5),true,(698977/1000000)⟩⟩, .regular ⟨.polynomial 22,[355, 353, 12],⟨areaIndex (0,3,4),true,(77669/250000)⟩⟩,
   .regular ⟨.polynomial 23,[356, 9, 331],⟨areaIndex (0,3,5),true,(375537/1000000)⟩⟩, .regular ⟨.polynomial 38,[354, 5, 328],⟨areaIndex (0,4,5),true,(294331/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 337, 331],⟨areaIndex (2,3,8),true,(323419/1000000)⟩⟩, .regular ⟨.polynomial 41,[14, 338, 27],⟨areaIndex (2,4,8),true,(298319/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[339, 14, 328],⟨areaIndex (2,8,9),true,(162901/500000)⟩⟩, .regular ⟨.polynomial 27,[366, 342, 21, 39, 327],⟨areaIndex (1,2,5),true,(55619/500000)⟩⟩,
   .regular ⟨.polynomial 28,[356, 343, 0, 36, 21],⟨areaIndex (1,2,4),true,(56999/500000)⟩⟩, .regular ⟨.polynomial 30,[366, 339, 7, 345, 299],⟨areaIndex (0,3,9),true,(175957/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[347, 340, 346, 27, 300],⟨areaIndex (3,5,9),true,(222403/1000000)⟩⟩, .regular ⟨.polynomial 4,[2, 27, 352, 346, 327],⟨areaIndex (2,4,7),true,(2741/25000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(2741/25000)⟩, ⟨areaIndex (3,5,9),true,(222403/1000000)⟩, ⟨areaIndex (0,3,9),true,(175957/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(56999/500000)⟩, ⟨areaIndex (1,2,5),true,(55619/500000)⟩, ⟨areaIndex (2,8,9),true,(162901/500000)⟩,
   ⟨areaIndex (2,4,8),true,(298319/1000000)⟩, ⟨areaIndex (2,3,8),true,(323419/1000000)⟩, ⟨areaIndex (0,4,5),true,(294331/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(375537/1000000)⟩, ⟨areaIndex (0,3,4),true,(77669/250000)⟩, ⟨areaIndex (1,4,5),true,(698977/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 31,[347, 342, 27, 29, 324],⟨areaIndex (2,3,4),true,(32609/250000)⟩⟩, .regular ⟨.polynomial 32,[10, 338, 9, 341, 326],⟨areaIndex (0,5,8),true,(27091/250000)⟩⟩,
   .regular ⟨.polynomial 7,[357, 339, 13, 342, 327],⟨areaIndex (1,5,8),true,(185487/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 340, 9, 343, 20],⟨areaIndex (3,4,8),true,(30217/250000)⟩⟩,
   .regular ⟨.polynomial 34,[370, 9, 22, 19, 6, 349, 17],⟨areaIndex (0,7,9),true,(155639/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 345, 350, 34, 11, 346, 30],⟨areaIndex (4,7,8),true,(5991/62500)⟩⟩,
   .regular ⟨.polynomial 35,[375, 341, 15, 351, 32, 345, 31],⟨areaIndex (0,7,8),true,(125837/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 342, 18, 352, 11, 1, 31],⟨areaIndex (1,7,8),true,(99197/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[371, 6, 345],⟨areaIndex (0,4,5),true,(73591/250000)⟩⟩, .regular ⟨.polynomial 16,[9, 354, 3],⟨areaIndex (2,4,8),true,(4664/15625)⟩⟩,
   .regular ⟨.polynomial 17,[6, 350, 347],⟨areaIndex (3,4,5),true,(76717/250000)⟩⟩, .regular ⟨.polynomial 40,[348, 5, 346],⟨areaIndex (4,5,7),true,(4404/15625)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(4404/15625)⟩, ⟨areaIndex (3,4,5),true,(76717/250000)⟩, ⟨areaIndex (2,4,8),true,(4664/15625)⟩,
   ⟨areaIndex (0,4,5),true,(73591/250000)⟩, ⟨areaIndex (1,7,8),true,(99197/1000000)⟩, ⟨areaIndex (0,7,8),true,(125837/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(5991/62500)⟩, ⟨areaIndex (0,7,9),true,(155639/1000000)⟩, ⟨areaIndex (3,4,8),true,(30217/250000)⟩,
   ⟨areaIndex (1,5,8),true,(185487/1000000)⟩, ⟨areaIndex (0,5,8),true,(27091/250000)⟩, ⟨areaIndex (2,3,4),true,(32609/250000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.support 18 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [17, 24] ⟨areaIndex (2,4,9),true,(29031/200000)⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (0,2,5),true,(73591/250000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,5),false,(173283/250000)⟩⟩, .regular ⟨.polynomial 21,[14],⟨areaIndex (2,4,5),false,(217391/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[317, 350, 11, 9, 26, 12, 358],⟨areaIndex (3,4,7),true,(31183/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[345, 5, 33, 370, 377, 16, 366],⟨areaIndex (2,3,7),true,(8591/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[346, 6, 34, 371, 21, 365],⟨areaIndex (2,4,7),true,(109659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[310, 13, 11, 372, 376, 6, 24],⟨areaIndex (2,7,9),true,(139829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[33, 359, 365, 2, 6, 29, 18],⟨areaIndex (0,5,7),true,(47411/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[5, 358, 336, 11, 5],⟨areaIndex (2,5,8),false,(119517/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[6, 359, 337, 12, 370, 364, 23],⟨areaIndex (3,8,9),true,(6871/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[35, 17, 368, 4, 27, 34, 20],⟨areaIndex (1,5,7),true,(55489/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(55489/250000)⟩, ⟨areaIndex (3,8,9),true,(6871/50000)⟩, ⟨areaIndex (2,5,8),false,(119517/250000)⟩,
   ⟨areaIndex (0,5,7),true,(47411/250000)⟩, ⟨areaIndex (2,7,9),true,(139829/1000000)⟩, ⟨areaIndex (2,4,7),true,(109659/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(8591/62500)⟩, ⟨areaIndex (3,4,7),true,(31183/250000)⟩, ⟨areaIndex (2,4,5),false,(217391/250000)⟩,
   ⟨areaIndex (2,3,5),false,(173283/250000)⟩, ⟨areaIndex (0,2,5),true,(73591/250000)⟩, ⟨areaIndex (2,4,9),true,(29031/200000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[349, 361, 364, 20, 33, 15],⟨areaIndex (0,5,8),true,(108369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[350, 362, 365, 21, 327, 10],⟨areaIndex (2,3,8),false,(259189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[351, 363, 366, 22, 25, 10],⟨areaIndex (2,4,8),false,(4537/8000)⟩⟩, .regular ⟨.polynomial 37,[19, 362],⟨areaIndex (1,4,5),true,(699047/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[394, 392, 11],⟨areaIndex (0,3,4),true,(77683/250000)⟩⟩, .regular ⟨.polynomial 23,[395, 8, 370],⟨areaIndex (0,3,5),true,(93911/250000)⟩⟩,
   .regular ⟨.polynomial 38,[393, 5, 367],⟨areaIndex (0,4,5),true,(294369/1000000)⟩⟩, .regular ⟨.polynomial 24,[13, 376, 370],⟨areaIndex (2,3,8),true,(5054/15625)⟩⟩,
   .regular ⟨.polynomial 41,[13, 377, 26],⟨areaIndex (2,4,8),true,(59703/200000)⟩⟩, .regular ⟨.polynomial 25,[378, 13, 367],⟨areaIndex (2,8,9),true,(325829/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[405, 381, 20, 37, 366],⟨areaIndex (1,2,5),true,(27819/250000)⟩⟩, .regular ⟨.polynomial 28,[395, 382, 0, 34, 20],⟨areaIndex (1,2,4),true,(14257/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(14257/125000)⟩, ⟨areaIndex (1,2,5),true,(27819/250000)⟩, ⟨areaIndex (2,8,9),true,(325829/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(59703/200000)⟩, ⟨areaIndex (2,3,8),true,(5054/15625)⟩, ⟨areaIndex (0,4,5),true,(294369/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(93911/250000)⟩, ⟨areaIndex (0,3,4),true,(77683/250000)⟩, ⟨areaIndex (1,4,5),true,(699047/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(4537/8000)⟩, ⟨areaIndex (2,3,8),false,(259189/500000)⟩, ⟨areaIndex (0,5,8),true,(108369/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 30,[405, 378, 7, 384, 338],⟨areaIndex (0,3,9),true,(87987/500000)⟩⟩, .regular ⟨.polynomial 3,[386, 379, 385, 26, 339],⟨areaIndex (3,5,9),true,(222463/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 26, 391, 385, 366],⟨areaIndex (2,4,7),true,(109677/1000000)⟩⟩, .regular ⟨.polynomial 31,[386, 381, 26, 28, 363],⟨areaIndex (2,3,4),true,(2039/15625)⟩⟩,
   .regular ⟨.polynomial 32,[10, 377, 9, 380, 365],⟨areaIndex (0,5,8),true,(108387/1000000)⟩⟩, .regular ⟨.polynomial 7,[396, 378, 13, 381, 366],⟨areaIndex (1,5,8),true,(92749/500000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 379, 9, 382, 20],⟨areaIndex (3,4,8),true,(120993/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 20, 9, 0, 17],⟨areaIndex (4,8,9),true,(31037/200000)⟩⟩,
   .regular ⟨.polynomial 9,[379, 8, 389, 16, 359, 397, 335],⟨areaIndex (2,5,7),true,(161407/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 385, 390, 34, 12, 386, 30],⟨areaIndex (4,7,8),true,(47971/500000)⟩⟩,
   .regular ⟨.polynomial 43,[388, 361, 33, 386, 394, 383, 348],⟨areaIndex (5,8,9),true,(127401/1000000)⟩⟩, .regular ⟨.polynomial 12,[11, 382, 19, 392, 12, 1, 31],⟨areaIndex (1,7,8),true,(49619/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(49619/500000)⟩, ⟨areaIndex (5,8,9),true,(127401/1000000)⟩, ⟨areaIndex (4,7,8),true,(47971/500000)⟩,
   ⟨areaIndex (2,5,7),true,(161407/1000000)⟩, ⟨areaIndex (4,8,9),true,(31037/200000)⟩, ⟨areaIndex (3,4,8),true,(120993/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(92749/500000)⟩, ⟨areaIndex (0,5,8),true,(108387/1000000)⟩, ⟨areaIndex (2,3,4),true,(2039/15625)⟩,
   ⟨areaIndex (2,4,7),true,(109677/1000000)⟩, ⟨areaIndex (3,5,9),true,(222463/1000000)⟩, ⟨areaIndex (0,3,9),true,(87987/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 36,[411, 7, 385],⟨areaIndex (0,4,5),true,(294387/1000000)⟩⟩, .regular ⟨.polynomial 14,[402, 1, 3],⟨areaIndex (1,4,8),true,(14409/50000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 390, 387],⟨areaIndex (3,4,5),true,(306993/1000000)⟩⟩, .regular ⟨.polynomial 40,[388, 5, 386],⟨areaIndex (4,5,7),true,(140971/500000)⟩⟩,
   .regular ⟨.polynomial 44,[389, 8, 5],⟨areaIndex (4,5,9),true,(187793/500000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (0,2,5),true,(294387/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,5),false,(693007/1000000)⟩⟩, .regular ⟨.polynomial 21,[15],⟨areaIndex (2,4,5),false,(13586/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[384, 4, 32, 409, 416, 16, 405],⟨areaIndex (2,3,7),true,(5499/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[385, 5, 33, 410, 21, 404],⟨areaIndex (2,4,7),true,(13711/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[32, 397, 403, 1, 4, 28, 17],⟨areaIndex (0,5,7),true,(189703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[33, 398, 404, 2, 19, 32],⟨areaIndex (2,4,7),false,(340223/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(340223/1000000)⟩, ⟨areaIndex (0,5,7),true,(189703/1000000)⟩, ⟨areaIndex (2,4,7),true,(13711/125000)⟩,
   ⟨areaIndex (2,3,7),true,(5499/40000)⟩, ⟨areaIndex (2,4,5),false,(13586/15625)⟩, ⟨areaIndex (2,3,5),false,(693007/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(294387/1000000)⟩, ⟨areaIndex (4,5,9),true,(187793/500000)⟩, ⟨areaIndex (4,5,7),true,(140971/500000)⟩,
   ⟨areaIndex (3,4,5),true,(306993/1000000)⟩, ⟨areaIndex (1,4,8),true,(14409/50000)⟩, ⟨areaIndex (0,4,5),true,(294387/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[4, 8, 15, 2, 408, 402, 22],⟨areaIndex (3,7,9),true,(109331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[34, 15, 406, 3, 26, 33, 19],⟨areaIndex (1,5,7),true,(3469/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[387, 399, 402, 19, 32, 13],⟨areaIndex (0,5,8),true,(10839/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[388, 400, 403, 20, 23, 7],⟨areaIndex (2,4,8),false,(22683/40000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(22683/40000)⟩, ⟨areaIndex (0,5,8),true,(10839/100000)⟩, ⟨areaIndex (1,5,7),true,(3469/15625)⟩,
   ⟨areaIndex (3,7,9),true,(109331/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93911/250000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(87987/500000)⟩, ⟨areaIndex (0,5,7),true,(189703/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(10839/100000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(699047/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(14409/50000)⟩, ⟨areaIndex (1,5,7),true,(3469/15625)⟩,
   ⟨areaIndex (2,3,5),false,(693007/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(13711/125000)⟩,
   ⟨areaIndex (2,4,7),false,(340223/1000000)⟩, ⟨areaIndex (2,4,8),false,(22683/40000)⟩, ⟨areaIndex (3,4,5),true,(306993/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(222463/1000000)⟩, ⟨areaIndex (3,7,9),true,(109331/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(140971/500000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(187793/500000)⟩]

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
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmppmpStage0
