module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppppmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(589857/1000000)), ((471817/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((471817/1000000),(881577/1000000)), ((436341/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((3731/20000),(788577/1000000)), ((188467/1000000),(336219/500000)), ((21133/200000),(35777/62500)), ((517677/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(121213/200000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(72702751619/125000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(956121019/1000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(9865675473/12500000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(52297248381/125000000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(53040259221/125000000000)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(471817/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (72702751619/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (956121019/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (9865675473/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (52297248381/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (53040259221/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (471817/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,1,3,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 7 2 3 4 5

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 8 1 4 5 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 3 7 0 1 4 5

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .affine (0,1,4,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (1,4,5,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,4,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,4,7,8)

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (3,4,5,8)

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

def terms15 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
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

def terms18 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,3) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,2,3) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (1,4,5) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,3,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,8,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (3,4,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨2,3,4,8,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 1 4 2 5 7 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 1 7 2 3 4 5

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 2 3 1 4 5 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 5 0 3 4 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 8 0 1 3 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 3 7 0 2 4 5

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 5 8 2 3 4 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 7 8 1 2 4 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 7 8 2 3 4 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 7 9 2 3 4 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,1,3,7)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,2,3,7)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (2,3,5,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (4,5,8,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def terms56 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .fan (0,1,4) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (1,3,5) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (2,3,5) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 2 8 0 1 4 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 3 5 2 4 7 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,2,4,7)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (1,4,7,8)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (2,3,7,8)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (0,4,5,8)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (0,4,5) 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨2,1,3,8,9⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨2,4,5,8,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 0 7 2 3 5 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 1 4 0 2 7 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 1 4 0 3 5 7

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .fan (4,5,9) 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨2,1,5,8,9⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 1 7 2 3 4 8

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 3 4 2 7 8 9

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 5 8 0 2 3 4

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .affine (2,4,5,7)

def clause88 : Clause := [(relation88.index facts true).getD []]

def terms89 : SignedPoly := [((-1),[(4,7,9),(2,4,9)]), ((-1023/1000),[(4,7,9)]), ((1023/1000),[(2,4,7)])]

def clause89 : Clause := [(terms89.index facts).getD []]

theorem clause89_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause89).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms89 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms89,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hbox hs,
   clause15_holds S hbox hs,
   clause16_holds S hbox hs,
   clause17_holds S hbox hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   clause56_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   clause89_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 19, 11],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[48, 17, 44, 24, 2],⟨areaIndex (0,3,4),true,(93399/500000)⟩⟩,
   .regular ⟨.polynomial 2,[38, 14, 28, 22, 5],⟨areaIndex (2,4,7),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 3,[34, 14, 28, 19, 6],⟨areaIndex (3,4,8),true,(25913/250000)⟩⟩,
   .regular ⟨.polynomial 4,[34, 15, 31, 17, 4],⟨areaIndex (1,5,8),true,(178817/1000000)⟩⟩, .regular ⟨.polynomial 5,[27, 16, 25, 18, 5],⟨areaIndex (2,5,8),true,(88933/500000)⟩⟩,
   .regular ⟨.polynomial 6,[29, 47, 22, 52, 26, 51, 8],⟨areaIndex (0,4,7),true,(1327/12500)⟩⟩, .regular ⟨.polynomial 7,[34, 25, 19, 40, 33, 1, 6],⟨areaIndex (1,5,7),true,(153873/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[35, 53, 51, 37, 58, 23, 16],⟨areaIndex (3,5,7),true,(125609/1000000)⟩⟩, .regular ⟨.polynomial 9,[58, 2, 35],⟨areaIndex (0,1,4),true,(913/3125)⟩⟩,
   .regular ⟨.polynomial 10,[13, 5, 21],⟨areaIndex (1,4,8),false,(3811/6250)⟩⟩, .regular ⟨.polynomial 11,[12, 5, 22],⟨areaIndex (2,4,8),false,(610711/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(610711/1000000)⟩, ⟨areaIndex (1,4,8),false,(3811/6250)⟩, ⟨areaIndex (0,1,4),true,(913/3125)⟩,
   ⟨areaIndex (3,5,7),true,(125609/1000000)⟩, ⟨areaIndex (1,5,7),true,(153873/1000000)⟩, ⟨areaIndex (0,4,7),true,(1327/12500)⟩,
   ⟨areaIndex (2,5,8),true,(88933/500000)⟩, ⟨areaIndex (1,5,8),true,(178817/1000000)⟩, ⟨areaIndex (3,4,8),true,(25913/250000)⟩,
   ⟨areaIndex (2,4,7),true,(25661/250000)⟩, ⟨areaIndex (0,3,4),true,(93399/500000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[9, 30, 22],⟨areaIndex (2,4,8),true,(72161/250000)⟩⟩, .regular ⟨.polynomial 13,[9, 26, 24],⟨areaIndex (3,4,5),true,(72413/250000)⟩⟩,
   .regular ⟨.polynomial 14,[12],⟨areaIndex (0,1,3),false,(406601/500000)⟩⟩, .regular ⟨.polynomial 15,[35],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 16,[30],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (3,5,9),false,(118097/200000)⟩⟩,
   .support 18 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [48, 0] ⟨areaIndex (1,5,9),true,(179399/1000000)⟩, .support 19 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [36, 7] ⟨areaIndex (2,4,9),true,(56221/500000)⟩,
   .regular ⟨.polynomial 20,[63],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (2,3,5),false,(177587/250000)⟩⟩,
   .regular ⟨.polynomial 22,[42],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[8, 52, 68, 72, 66, 50, 9],⟨areaIndex (4,5,7),true,(163839/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(163839/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(177587/250000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(56221/500000)⟩, ⟨areaIndex (1,5,9),true,(179399/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(118097/200000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (0,1,3),false,(406601/500000)⟩, ⟨areaIndex (3,4,5),true,(72413/250000)⟩, ⟨areaIndex (2,4,8),true,(72161/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[9, 53, 69, 73, 66, 49, 20],⟨areaIndex (4,7,8),true,(115489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[10, 54, 70, 74, 65, 20, 38],⟨areaIndex (5,7,8),true,(51407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[34, 52, 19, 75, 70, 54, 40],⟨areaIndex (3,7,9),true,(28729/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[33, 38, 67, 69, 32, 31],⟨areaIndex (0,8,9),false,(154929/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[34, 39, 68, 70, 73, 43, 19],⟨areaIndex (3,7,8),true,(24227/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[1, 38, 67, 68, 27, 25, 43],⟨areaIndex (3,4,7),true,(105539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[33, 6, 22, 56, 67, 53, 52],⟨areaIndex (2,3,7),true,(65881/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[34, 7, 23, 57, 67, 51],⟨areaIndex (2,4,7),true,(107779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[35, 43, 27, 57, 67, 33],⟨areaIndex (2,5,8),false,(499767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[22, 8, 57, 59, 65, 13, 50],⟨areaIndex (2,7,9),true,(124333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[35, 45, 28, 21, 85, 24, 84],⟨areaIndex (0,1,8),true,(66591/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,2, false⟩,[36, 46, 29, 22, 82, 14],⟨areaIndex (0,2,8),true,(93271/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(93271/500000)⟩, ⟨areaIndex (0,1,8),true,(66591/500000)⟩, ⟨areaIndex (2,7,9),true,(124333/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(499767/1000000)⟩, ⟨areaIndex (2,4,7),true,(107779/1000000)⟩, ⟨areaIndex (2,3,7),true,(65881/500000)⟩,
   ⟨areaIndex (3,4,7),true,(105539/1000000)⟩, ⟨areaIndex (3,7,8),true,(24227/250000)⟩, ⟨areaIndex (0,8,9),false,(154929/200000)⟩,
   ⟨areaIndex (3,7,9),true,(28729/250000)⟩, ⟨areaIndex (5,7,8),true,(51407/500000)⟩, ⟨areaIndex (4,7,8),true,(115489/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[37, 47, 30, 23, 59, 22],⟨areaIndex (3,4,8),true,(107329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[25, 12, 55, 5, 88, 27, 2],⟨areaIndex (0,1,7),true,(130419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[26, 13, 56, 6, 85, 2],⟨areaIndex (0,2,7),true,(10477/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[27, 14, 57, 7, 74, 66, 34],⟨areaIndex (1,5,7),true,(99833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[40, 51, 53, 3, 88, 87, 19],⟨areaIndex (0,2,8),true,(30983/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, true⟩,[41, 52, 54, 4, 72, 44],⟨areaIndex (1,4,8),false,(28819/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[42, 53, 55, 5, 19, 20],⟨areaIndex (2,3,8),false,(532111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[43, 54, 56, 6, 66, 44],⟨areaIndex (2,4,8),false,(290359/500000)⟩⟩,
   .regular ⟨.polynomial 23,[68, 18],⟨areaIndex (1,4,5),true,(87833/125000)⟩⟩, .regular ⟨.polynomial 24,[63, 19],⟨areaIndex (2,4,5),true,(87833/125000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 91, 75],⟨areaIndex (0,1,3),true,(316419/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 92, 16],⟨areaIndex (0,2,3),true,(82383/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(82383/250000)⟩, ⟨areaIndex (0,1,3),true,(316419/1000000)⟩, ⟨areaIndex (2,4,5),true,(87833/125000)⟩,
   ⟨areaIndex (1,4,5),true,(87833/125000)⟩, ⟨areaIndex (2,4,8),false,(290359/500000)⟩, ⟨areaIndex (2,3,8),false,(532111/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(28819/50000)⟩, ⟨areaIndex (0,2,8),true,(30983/100000)⟩, ⟨areaIndex (1,5,7),true,(99833/500000)⟩,
   ⟨areaIndex (0,2,7),true,(10477/100000)⟩, ⟨areaIndex (0,1,7),true,(130419/1000000)⟩, ⟨areaIndex (3,4,8),true,(107329/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[93, 86, 21],⟨areaIndex (0,3,9),true,(75229/250000)⟩⟩, .regular ⟨.polynomial 28,[52, 75, 9],⟨areaIndex (4,5,7),false,(588911/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[19, 68, 21],⟨areaIndex (2,3,8),true,(32167/100000)⟩⟩, .regular ⟨.polynomial 30,[19, 69, 26],⟨areaIndex (2,4,8),true,(79067/250000)⟩⟩,
   .regular ⟨.polynomial 31,[70, 18, 61],⟨areaIndex (2,8,9),true,(310333/1000000)⟩⟩, .regular ⟨.polynomial 32,[16, 66, 64],⟨areaIndex (3,4,5),true,(293329/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[105, 8, 33, 90, 61],⟨areaIndex (1,2,5),true,(51779/500000)⟩⟩, .regular ⟨.polynomial 34,[62, 33, 34, 78, 9],⟨areaIndex (0,2,3),false,(844197/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 74, 15, 25, 13],⟨areaIndex (0,2,7),true,(67157/500000)⟩⟩, .regular ⟨.polynomial 36,[94, 11, 2, 80, 35],⟨areaIndex (1,2,4),true,(54629/500000)⟩⟩,
   .regular ⟨.polynomial 37,[81, 5, 79, 6, 15],⟨areaIndex (2,4,9),true,(124341/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 73, 80, 22, 36],⟨areaIndex (3,8,9),true,(65191/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(65191/500000)⟩, ⟨areaIndex (2,4,9),true,(124341/1000000)⟩, ⟨areaIndex (1,2,4),true,(54629/500000)⟩,
   ⟨areaIndex (0,2,7),true,(67157/500000)⟩, ⟨areaIndex (0,2,3),false,(844197/1000000)⟩, ⟨areaIndex (1,2,5),true,(51779/500000)⟩,
   ⟨areaIndex (3,4,5),true,(293329/1000000)⟩, ⟨areaIndex (2,8,9),true,(310333/1000000)⟩, ⟨areaIndex (2,4,8),true,(79067/250000)⟩,
   ⟨areaIndex (2,3,8),true,(32167/100000)⟩, ⟨areaIndex (4,5,7),false,(588911/1000000)⟩, ⟨areaIndex (0,3,9),true,(75229/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 1,[107, 6, 103, 83, 61],⟨areaIndex (0,3,4),true,(97233/500000)⟩⟩, .regular ⟨.polynomial 2,[3, 37, 87, 15, 64],⟨areaIndex (2,4,7),true,(7171/62500)⟩⟩,
   .regular ⟨.polynomial 39,[16, 76, 3, 8, 45],⟨areaIndex (2,3,4),true,(25871/200000)⟩⟩, .regular ⟨.polynomial 39,[17, 77, 4, 9, 40],⟨areaIndex (4,5,9),true,(166373/500000)⟩⟩,
   .regular ⟨.polynomial 4,[94, 75, 19, 77, 64],⟨areaIndex (1,5,8),true,(90101/500000)⟩⟩, .regular ⟨.polynomial 5,[87, 76, 19, 78, 65],⟨areaIndex (2,5,8),true,(179251/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[15, 77, 14, 79, 33],⟨areaIndex (3,4,8),true,(118711/1000000)⟩⟩, .regular ⟨.polynomial 41,[15, 7, 14, 0, 24],⟨areaIndex (4,8,9),true,(18341/125000)⟩⟩,
   .regular ⟨.polynomial 42,[42, 10, 86, 23, 2, 94, 26],⟨areaIndex (2,5,7),true,(161787/1000000)⟩⟩, .regular ⟨.polynomial 43,[6, 29, 15, 103, 91, 95, 70],⟨areaIndex (1,3,7),true,(104377/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[25, 91, 6, 107, 51, 7, 48],⟨areaIndex (1,4,9),true,(84113/500000)⟩⟩, .regular ⟨.polynomial 45,[10, 2, 41, 50, 116, 25, 49],⟨areaIndex (0,4,7),true,(177737/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(177737/1000000)⟩, ⟨areaIndex (1,4,9),true,(84113/500000)⟩, ⟨areaIndex (1,3,7),true,(104377/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(161787/1000000)⟩, ⟨areaIndex (4,8,9),true,(18341/125000)⟩, ⟨areaIndex (3,4,8),true,(118711/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(179251/1000000)⟩, ⟨areaIndex (1,5,8),true,(90101/500000)⟩, ⟨areaIndex (4,5,9),true,(166373/500000)⟩,
   ⟨areaIndex (2,3,4),true,(25871/200000)⟩, ⟨areaIndex (2,4,7),true,(7171/62500)⟩, ⟨areaIndex (0,3,4),true,(97233/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[25, 90, 2, 31, 117, 105, 29],⟨areaIndex (0,1,7),true,(132331/1000000)⟩⟩, .regular ⟨.polynomial 47,[27, 118, 116, 42, 52, 43, 80],⟨areaIndex (3,5,7),true,(74613/500000)⟩⟩,
   .regular ⟨.polynomial 48,[88, 8, 15, 87, 95, 85, 51],⟨areaIndex (5,8,9),true,(30133/250000)⟩⟩, .regular ⟨.polynomial 49,[17, 49, 30, 93, 20, 50, 76],⟨areaIndex (1,7,8),true,(50217/500000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 85, 90, 94, 97, 51, 60],⟨areaIndex (3,7,8),true,(51339/500000)⟩⟩, .regular ⟨.polynomial 51,[14, 86, 10, 43, 25, 50, 34],⟨areaIndex (4,7,9),true,(14831/125000)⟩⟩,
   .regular ⟨.polynomial 52,[5, 123, 8],⟨areaIndex (0,1,3),true,(82427/250000)⟩⟩, .regular ⟨.polynomial 9,[6, 7, 105],⟨areaIndex (0,1,4),true,(100767/250000)⟩⟩,
   .regular ⟨.polynomial 53,[23, 125, 49],⟨areaIndex (0,2,3),true,(89769/250000)⟩⟩, .regular ⟨.polynomial 54,[50, 12, 7],⟨areaIndex (2,3,5),true,(17711/40000)⟩⟩,
   .regular ⟨.polynomial 12,[20, 100, 57],⟨areaIndex (2,4,8),true,(12929/40000)⟩⟩, .regular ⟨.polynomial 13,[16, 96, 94],⟨areaIndex (3,4,5),true,(304711/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(304711/1000000)⟩, ⟨areaIndex (2,4,8),true,(12929/40000)⟩, ⟨areaIndex (2,3,5),true,(17711/40000)⟩,
   ⟨areaIndex (0,2,3),true,(89769/250000)⟩, ⟨areaIndex (0,1,4),true,(100767/250000)⟩, ⟨areaIndex (0,1,3),true,(82427/250000)⟩,
   ⟨areaIndex (4,7,9),true,(14831/125000)⟩, ⟨areaIndex (3,7,8),true,(51339/500000)⟩, ⟨areaIndex (1,7,8),true,(50217/500000)⟩,
   ⟨areaIndex (5,8,9),true,(30133/250000)⟩, ⟨areaIndex (3,5,7),true,(74613/500000)⟩, ⟨areaIndex (0,1,7),true,(132331/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 55,[95, 16, 9],⟨areaIndex (4,5,9),true,(18013/50000)⟩⟩, .regular ⟨.polynomial 14,[24],⟨areaIndex (0,1,3),false,(402767/500000)⟩⟩,
   .regular ⟨.polynomial 15,[40],⟨areaIndex (2,4,9),false,(37167/125000)⟩⟩, .regular ⟨.polynomial 56,[2],⟨areaIndex (2,5,9),false,(31987/50000)⟩⟩,
   .support 19 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [35, 44] ⟨areaIndex (2,4,9),true,(16771/125000)⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,3,5),false,(695289/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[8],⟨areaIndex (3,4,5),false,(22289/40000)⟩⟩, .regular ⟨.polynomial 22,[28],⟨areaIndex (2,4,5),false,(174129/200000)⟩⟩,
   .regular ⟨.polynomial 22,[46],⟨areaIndex (2,3,4),false,(37167/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[7, 23, 138, 20, 136, 48, 9],⟨areaIndex (4,5,7),true,(41517/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[8, 24, 139, 21, 134, 29, 107],⟨areaIndex (5,7,8),true,(103067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[39, 64, 140, 38, 137, 12, 28],⟨areaIndex (4,7,8),true,(122453/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(122453/1000000)⟩, ⟨areaIndex (5,7,8),true,(103067/1000000)⟩, ⟨areaIndex (4,5,7),true,(41517/125000)⟩,
   ⟨areaIndex (2,3,4),false,(37167/125000)⟩, ⟨areaIndex (2,4,5),false,(174129/200000)⟩, ⟨areaIndex (3,4,5),false,(22289/40000)⟩,
   ⟨areaIndex (2,3,5),false,(695289/1000000)⟩, ⟨areaIndex (2,4,9),true,(16771/125000)⟩, ⟨areaIndex (2,5,9),false,(31987/50000)⟩,
   ⟨areaIndex (2,4,9),false,(37167/125000)⟩, ⟨areaIndex (0,1,3),false,(402767/500000)⟩, ⟨areaIndex (4,5,9),true,(18013/50000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[103, 34, 24, 39, 47, 117, 110],⟨areaIndex (3,7,9),true,(120059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[102, 19, 135, 25, 148, 39, 129],⟨areaIndex (1,2,7),true,(94717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[101, 4, 58, 124, 135, 35, 16],⟨areaIndex (2,3,7),true,(34533/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[102, 5, 59, 125, 41, 53],⟨areaIndex (2,4,7),true,(115289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[58, 4, 24, 126, 132, 11, 47],⟨areaIndex (2,7,9),true,(3381/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[58, 24, 119, 2, 20, 60],⟨areaIndex (0,2,7),true,(143187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[10, 113, 36, 19, 153, 22, 152],⟨areaIndex (0,1,8),true,(156837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[11, 114, 37, 20, 11],⟨areaIndex (2,5,8),false,(22721/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[12, 115, 38, 21, 17, 16],⟨areaIndex (2,8,9),false,(50091/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[13, 116, 39, 22, 42, 21],⟨areaIndex (3,4,8),true,(6347/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[62, 10, 124, 6, 157, 26, 3],⟨areaIndex (0,1,7),true,(155329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[63, 11, 125, 7, 86, 150, 147],⟨areaIndex (0,5,7),true,(20251/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(20251/125000)⟩, ⟨areaIndex (0,1,7),true,(155329/1000000)⟩, ⟨areaIndex (3,4,8),true,(6347/50000)⟩,
   ⟨areaIndex (2,8,9),false,(50091/100000)⟩, ⟨areaIndex (2,5,8),false,(22721/50000)⟩, ⟨areaIndex (0,1,8),true,(156837/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(143187/1000000)⟩, ⟨areaIndex (2,7,9),true,(3381/25000)⟩, ⟨areaIndex (2,4,7),true,(115289/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(34533/250000)⟩, ⟨areaIndex (1,2,7),true,(94717/1000000)⟩, ⟨areaIndex (3,7,9),true,(120059/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[64, 12, 126, 8, 53, 63, 43],⟨areaIndex (1,5,7),true,(107359/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[4, 118, 8, 127, 46, 3, 123],⟨areaIndex (3,4,7),true,(108913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[19, 121, 123, 4, 31, 30, 160],⟨areaIndex (0,1,8),true,(2879/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[20, 122, 124, 5, 30, 158, 90],⟨areaIndex (0,2,8),true,(64909/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, true⟩,[21, 123, 125, 6, 143, 115],⟨areaIndex (1,4,8),false,(563017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[22, 124, 126, 7, 20, 23],⟨areaIndex (2,3,8),false,(512829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[23, 125, 127, 8, 51, 22],⟨areaIndex (2,4,8),false,(279219/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[65, 20, 19, 126, 57, 60, 17],⟨areaIndex (1,2,8),true,(991/10000)⟩⟩,
   .regular ⟨.polynomial 23,[40, 21],⟨areaIndex (1,4,5),true,(710351/1000000)⟩⟩, .regular ⟨.polynomial 24,[135, 22],⟨areaIndex (2,4,5),true,(702917/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[11, 46, 144],⟨areaIndex (0,1,4),true,(213033/500000)⟩⟩, .regular ⟨.polynomial 26,[17, 164, 20],⟨areaIndex (0,2,3),true,(374319/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(374319/1000000)⟩, ⟨areaIndex (0,1,4),true,(213033/500000)⟩, ⟨areaIndex (2,4,5),true,(702917/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(710351/1000000)⟩, ⟨areaIndex (1,2,8),true,(991/10000)⟩, ⟨areaIndex (2,4,8),false,(279219/500000)⟩,
   ⟨areaIndex (2,3,8),false,(512829/1000000)⟩, ⟨areaIndex (1,4,8),false,(563017/1000000)⟩, ⟨areaIndex (0,2,8),true,(64909/200000)⟩,
   ⟨areaIndex (0,1,8),true,(2879/15625)⟩, ⟨areaIndex (3,4,7),true,(108913/1000000)⟩, ⟨areaIndex (1,5,7),true,(107359/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 27,[165, 158, 23],⟨areaIndex (0,3,9),true,(306059/1000000)⟩⟩, .regular ⟨.polynomial 58,[51, 12, 47],⟨areaIndex (1,3,5),true,(468321/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[23, 53, 48],⟨areaIndex (2,3,5),true,(89829/200000)⟩⟩, .regular ⟨.polynomial 29,[24, 141, 46],⟨areaIndex (2,3,8),true,(33381/100000)⟩⟩,
   .regular ⟨.polynomial 30,[24, 142, 28],⟨areaIndex (2,4,8),true,(165371/500000)⟩⟩, .regular ⟨.polynomial 31,[143, 24, 134],⟨areaIndex (2,8,9),true,(8031/25000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 139, 137],⟨areaIndex (3,4,5),true,(15647/50000)⟩⟩, .regular ⟨.polynomial 33,[178, 9, 106, 69, 134],⟨areaIndex (1,2,5),true,(10873/100000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 146, 16, 29, 14],⟨areaIndex (0,2,7),true,(77649/500000)⟩⟩, .regular ⟨.polynomial 60,[1, 40, 161, 11, 41],⟨areaIndex (1,2,4),true,(124987/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[67, 4, 151, 5, 16],⟨areaIndex (2,4,9),true,(8813/62500)⟩⟩, .regular ⟨.polynomial 38,[7, 145, 152, 25, 38],⟨areaIndex (3,8,9),true,(9007/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(9007/62500)⟩, ⟨areaIndex (2,4,9),true,(8813/62500)⟩, ⟨areaIndex (1,2,4),true,(124987/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(77649/500000)⟩, ⟨areaIndex (1,2,5),true,(10873/100000)⟩, ⟨areaIndex (3,4,5),true,(15647/50000)⟩,
   ⟨areaIndex (2,8,9),true,(8031/25000)⟩, ⟨areaIndex (2,4,8),true,(165371/500000)⟩, ⟨areaIndex (2,3,8),true,(33381/100000)⟩,
   ⟨areaIndex (2,3,5),true,(89829/200000)⟩, ⟨areaIndex (1,3,5),true,(468321/1000000)⟩, ⟨areaIndex (0,3,9),true,(306059/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 1,[179, 5, 175, 69, 40],⟨areaIndex (0,3,4),true,(211039/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 39, 159, 15, 136],⟨areaIndex (2,4,7),true,(121241/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[17, 148, 63, 7, 117],⟨areaIndex (1,3,4),true,(18851/125000)⟩⟩, .regular ⟨.polynomial 39,[17, 149, 4, 8, 118],⟨areaIndex (2,3,4),true,(139109/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[115, 9, 179, 13, 44],⟨areaIndex (0,3,5),true,(244211/1000000)⟩⟩, .regular ⟨.polynomial 4,[15, 148, 20, 150, 46],⟨areaIndex (1,5,8),true,(98359/500000)⟩⟩,
   .regular ⟨.polynomial 5,[15, 149, 20, 151, 47],⟨areaIndex (2,5,8),true,(192277/1000000)⟩⟩, .regular ⟨.polynomial 40,[15, 150, 14, 152, 35],⟨areaIndex (3,4,8),true,(34001/250000)⟩⟩,
   .regular ⟨.polynomial 41,[15, 8, 14, 0, 26],⟨areaIndex (4,8,9),true,(22267/125000)⟩⟩, .regular ⟨.polynomial 63,[162, 0, 15, 155, 54],⟨areaIndex (3,8,9),true,(156193/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 34, 15, 13, 24, 187, 52],⟨areaIndex (0,4,7),true,(196331/1000000)⟩⟩, .regular ⟨.polynomial 42,[48, 13, 161, 26, 4, 169, 30],⟨areaIndex (2,5,7),true,(171977/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(171977/1000000)⟩, ⟨areaIndex (0,4,7),true,(196331/1000000)⟩, ⟨areaIndex (3,8,9),true,(156193/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(22267/125000)⟩, ⟨areaIndex (3,4,8),true,(34001/250000)⟩, ⟨areaIndex (2,5,8),true,(192277/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(98359/500000)⟩, ⟨areaIndex (0,3,5),true,(244211/1000000)⟩, ⟨areaIndex (2,3,4),true,(139109/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(18851/125000)⟩, ⟨areaIndex (2,4,7),true,(121241/1000000)⟩, ⟨areaIndex (0,3,4),true,(211039/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 43,[8, 35, 17, 46, 21, 170, 52],⟨areaIndex (1,3,7),true,(14541/125000)⟩⟩, .regular ⟨.polynomial 64,[26, 163, 171, 33, 2, 29, 30],⟨areaIndex (0,1,7),true,(39961/250000)⟩⟩,
   .regular ⟨.polynomial 65,[12, 159, 164, 19, 21, 72, 56],⟨areaIndex (4,7,8),true,(6453/50000)⟩⟩, .regular ⟨.polynomial 47,[29, 192, 190, 48, 126, 37, 154],⟨areaIndex (3,5,7),true,(152337/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[162, 9, 17, 161, 169, 159, 55],⟨areaIndex (5,8,9),true,(33333/250000)⟩⟩, .regular ⟨.polynomial 49,[19, 54, 32, 167, 21, 2, 57],⟨areaIndex (1,7,8),true,(106791/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[14, 159, 164, 168, 171, 3, 63],⟨areaIndex (3,7,8),true,(22593/200000)⟩⟩, .regular ⟨.polynomial 51,[15, 160, 11, 50, 26, 54, 37],⟨areaIndex (4,7,9),true,(138523/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 197, 7],⟨areaIndex (0,1,3),true,(92293/250000)⟩⟩, .regular ⟨.polynomial 9,[7, 10, 179],⟨areaIndex (0,1,4),true,(17967/40000)⟩⟩,
   .regular ⟨.polynomial 53,[25, 199, 55],⟨areaIndex (0,2,3),true,(38643/100000)⟩⟩, .regular ⟨.polynomial 66,[26, 12, 21],⟨areaIndex (0,2,4),true,(47287/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(47287/100000)⟩, ⟨areaIndex (0,2,3),true,(38643/100000)⟩, ⟨areaIndex (0,1,4),true,(17967/40000)⟩,
   ⟨areaIndex (0,1,3),true,(92293/250000)⟩, ⟨areaIndex (4,7,9),true,(138523/1000000)⟩, ⟨areaIndex (3,7,8),true,(22593/200000)⟩,
   ⟨areaIndex (1,7,8),true,(106791/1000000)⟩, ⟨areaIndex (5,8,9),true,(33333/250000)⟩, ⟨areaIndex (3,5,7),true,(152337/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(6453/50000)⟩, ⟨areaIndex (0,1,7),true,(39961/250000)⟩, ⟨areaIndex (1,3,7),true,(14541/125000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 67,[182, 6, 9],⟨areaIndex (1,4,8),true,(328851/1000000)⟩⟩, .regular ⟨.polynomial 54,[58, 13, 9],⟨areaIndex (2,3,5),true,(231223/500000)⟩⟩,
   .regular ⟨.polynomial 68,[59, 176, 7],⟨areaIndex (2,3,8),true,(344097/1000000)⟩⟩, .regular ⟨.polynomial 12,[25, 177, 12],⟨areaIndex (2,4,8),true,(343301/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 173, 171],⟨areaIndex (3,4,5),true,(80501/250000)⟩⟩, .regular ⟨.polynomial 55,[172, 20, 12],⟨areaIndex (4,5,9),true,(101117/250000)⟩⟩,
   .regular ⟨.polynomial 14,[29],⟨areaIndex (0,1,3),false,(788961/1000000)⟩⟩, .regular ⟨.polynomial 15,[45],⟨areaIndex (2,4,9),false,(297083/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[33],⟨areaIndex (2,4,5),false,(53687/62500)⟩⟩, .regular ⟨.polynomial 56,[3],⟨areaIndex (2,5,9),false,(148883/250000)⟩⟩,
   .support 19 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [40, 51] ⟨areaIndex (2,4,9),true,(3647/25000)⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (2,3,5),false,(169499/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(169499/250000)⟩, ⟨areaIndex (2,4,9),true,(3647/25000)⟩, ⟨areaIndex (2,5,9),false,(148883/250000)⟩,
   ⟨areaIndex (2,4,5),false,(53687/62500)⟩, ⟨areaIndex (2,4,9),false,(297083/1000000)⟩, ⟨areaIndex (0,1,3),false,(788961/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(101117/250000)⟩, ⟨areaIndex (3,4,5),true,(80501/250000)⟩, ⟨areaIndex (2,4,8),true,(343301/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(344097/1000000)⟩, ⟨areaIndex (2,3,5),true,(231223/500000)⟩, ⟨areaIndex (1,4,8),true,(328851/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 21,[10],⟨areaIndex (3,4,5),false,(268777/500000)⟩⟩, .regular ⟨.polynomial 22,[51],⟨areaIndex (2,3,4),false,(297083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[7, 25, 215, 24, 213, 53, 9],⟨areaIndex (4,5,7),true,(169279/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[8, 26, 216, 25, 213, 14, 31],⟨areaIndex (4,7,8),true,(129513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[9, 27, 217, 26, 212, 34, 185],⟨areaIndex (5,7,8),true,(4209/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[180, 39, 30, 44, 52, 194, 187],⟨areaIndex (3,7,9),true,(122301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[179, 22, 212, 31, 225, 44, 206],⟨areaIndex (1,2,7),true,(96379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[178, 4, 66, 201, 45, 57],⟨areaIndex (2,4,7),true,(15269/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,3, false⟩,[63, 4, 26, 202, 213, 40, 17],⟨areaIndex (2,3,7),true,(71611/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[64, 5, 27, 203, 209, 10, 51],⟨areaIndex (2,7,9),true,(140731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[64, 27, 196, 1, 23, 66],⟨areaIndex (0,2,7),true,(40179/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[14, 8, 35, 3, 14],⟨areaIndex (4,5,7),false,(564863/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(564863/1000000)⟩, ⟨areaIndex (0,2,7),true,(40179/250000)⟩, ⟨areaIndex (2,7,9),true,(140731/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(71611/500000)⟩, ⟨areaIndex (2,4,7),true,(15269/125000)⟩, ⟨areaIndex (1,2,7),true,(96379/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(122301/1000000)⟩, ⟨areaIndex (5,7,8),true,(4209/40000)⟩, ⟨areaIndex (4,7,8),true,(129513/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(169279/500000)⟩, ⟨areaIndex (2,3,4),false,(297083/1000000)⟩, ⟨areaIndex (3,4,5),false,(268777/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[15, 191, 41, 20, 15],⟨areaIndex (2,5,8),false,(422691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[16, 192, 42, 21, 17, 15],⟨areaIndex (2,8,9),false,(464251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[17, 193, 43, 22, 46, 21],⟨areaIndex (3,4,8),true,(143751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[68, 11, 201, 7, 234, 29, 72],⟨areaIndex (0,1,7),true,(172277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[69, 12, 202, 8, 163, 227, 224],⟨areaIndex (0,5,7),true,(20889/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[70, 13, 203, 9, 57, 68, 47],⟨areaIndex (1,5,7),true,(228167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[4, 195, 8, 204, 50, 3, 200],⟨areaIndex (3,4,7),true,(117621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[18, 198, 200, 4, 34, 33, 237],⟨areaIndex (0,1,8),true,(202399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[19, 199, 201, 5, 33, 32, 167],⟨areaIndex (0,2,8),true,(165563/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, true⟩,[20, 200, 202, 6, 54, 192],⟨areaIndex (1,4,8),false,(550451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[21, 201, 203, 7, 20, 22],⟨areaIndex (2,3,8),false,(494799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[22, 202, 204, 8, 55, 26],⟨areaIndex (2,4,8),false,(107541/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(107541/200000)⟩, ⟨areaIndex (2,3,8),false,(494799/1000000)⟩, ⟨areaIndex (1,4,8),false,(550451/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(165563/500000)⟩, ⟨areaIndex (0,1,8),true,(202399/1000000)⟩, ⟨areaIndex (3,4,7),true,(117621/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(228167/1000000)⟩, ⟨areaIndex (0,5,7),true,(20889/125000)⟩, ⟨areaIndex (0,1,7),true,(172277/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(143751/1000000)⟩, ⟨areaIndex (2,8,9),false,(464251/1000000)⟩, ⟨areaIndex (2,5,8),false,(422691/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[23, 203, 205, 9, 34, 74],⟨areaIndex (2,5,8),true,(100807/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[13, 20, 21, 204, 63, 65, 18],⟨areaIndex (1,2,8),true,(5227/50000)⟩⟩,
   .regular ⟨.polynomial 23,[44, 21],⟨areaIndex (1,4,5),true,(359433/500000)⟩⟩, .regular ⟨.polynomial 24,[213, 22],⟨areaIndex (2,4,5),true,(28203/40000)⟩⟩,
   .regular ⟨.polynomial 57,[12, 53, 222],⟨areaIndex (0,1,4),true,(57701/125000)⟩⟩, .regular ⟨.polynomial 26,[18, 242, 20],⟨areaIndex (0,2,3),true,(198469/500000)⟩⟩,
   .regular ⟨.polynomial 27,[243, 236, 24],⟨areaIndex (0,3,9),true,(308301/1000000)⟩⟩, .regular ⟨.polynomial 58,[54, 13, 51],⟨areaIndex (1,3,5),true,(7763/15625)⟩⟩,
   .regular ⟨.polynomial 59,[23, 56, 52],⟨areaIndex (2,3,5),true,(29221/62500)⟩⟩, .regular ⟨.polynomial 29,[24, 219, 50],⟨areaIndex (2,3,8),true,(349187/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[26, 220, 30],⟨areaIndex (2,4,8),true,(68933/200000)⟩⟩, .regular ⟨.polynomial 31,[221, 25, 212],⟨areaIndex (2,8,9),true,(326731/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(326731/1000000)⟩, ⟨areaIndex (2,4,8),true,(68933/200000)⟩, ⟨areaIndex (2,3,8),true,(349187/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(29221/62500)⟩, ⟨areaIndex (1,3,5),true,(7763/15625)⟩, ⟨areaIndex (0,3,9),true,(308301/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(198469/500000)⟩, ⟨areaIndex (0,1,4),true,(57701/125000)⟩, ⟨areaIndex (2,4,5),true,(28203/40000)⟩,
   ⟨areaIndex (1,4,5),true,(359433/500000)⟩, ⟨areaIndex (1,2,8),true,(5227/50000)⟩, ⟨areaIndex (2,5,8),true,(100807/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 32,[21, 217, 215],⟨areaIndex (3,4,5),true,(329751/1000000)⟩⟩, .regular ⟨.polynomial 33,[256, 9, 184, 75, 212],⟨areaIndex (1,2,5),true,(22787/200000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 224, 17, 29, 15],⟨areaIndex (0,2,7),true,(42613/250000)⟩⟩, .regular ⟨.polynomial 60,[1, 40, 239, 11, 41],⟨areaIndex (1,2,4),true,(27603/200000)⟩⟩,
   .regular ⟨.polynomial 37,[72, 4, 229, 5, 17],⟨areaIndex (2,4,9),true,(156639/1000000)⟩⟩, .regular ⟨.polynomial 69,[11, 4, 72, 73, 41],⟨areaIndex (0,3,4),true,(243161/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[2, 5, 15, 74, 45],⟨areaIndex (1,3,4),true,(169397/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 40, 237, 15, 214],⟨areaIndex (2,4,7),true,(127383/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 226, 3, 7, 195],⟨areaIndex (2,3,4),true,(37231/250000)⟩⟩, .regular ⟨.polynomial 62,[192, 8, 256, 12, 48],⟨areaIndex (0,3,5),true,(129479/500000)⟩⟩,
   .regular ⟨.polynomial 71,[193, 225, 257, 21, 49],⟨areaIndex (0,5,8),true,(9569/100000)⟩⟩, .regular ⟨.polynomial 4,[15, 226, 20, 228, 46],⟨areaIndex (1,5,8),true,(105161/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(105161/500000)⟩, ⟨areaIndex (0,5,8),true,(9569/100000)⟩, ⟨areaIndex (0,3,5),true,(129479/500000)⟩,
   ⟨areaIndex (2,3,4),true,(37231/250000)⟩, ⟨areaIndex (2,4,7),true,(127383/1000000)⟩, ⟨areaIndex (1,3,4),true,(169397/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(243161/1000000)⟩, ⟨areaIndex (2,4,9),true,(156639/1000000)⟩, ⟨areaIndex (1,2,4),true,(27603/200000)⟩,
   ⟨areaIndex (0,2,7),true,(42613/250000)⟩, ⟨areaIndex (1,2,5),true,(22787/200000)⟩, ⟨areaIndex (3,4,5),true,(329751/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 5,[15, 227, 20, 229, 47],⟨areaIndex (2,5,8),true,(50717/250000)⟩⟩, .regular ⟨.polynomial 40,[15, 228, 14, 230, 36],⟨areaIndex (3,4,8),true,(7633/50000)⟩⟩,
   .regular ⟨.polynomial 41,[15, 76, 14, 0, 27],⟨areaIndex (4,8,9),true,(104803/500000)⟩⟩, .regular ⟨.polynomial 63,[240, 0, 15, 233, 55],⟨areaIndex (3,8,9),true,(20987/125000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 35, 15, 13, 24, 265, 52],⟨areaIndex (0,4,7),true,(108161/500000)⟩⟩, .regular ⟨.polynomial 42,[48, 13, 239, 26, 4, 247, 31],⟨areaIndex (2,5,7),true,(5691/31250)⟩⟩,
   .regular ⟨.polynomial 43,[9, 36, 17, 47, 21, 248, 57],⟨areaIndex (1,3,7),true,(63587/500000)⟩⟩, .regular ⟨.polynomial 64,[26, 241, 249, 34, 2, 29, 31],⟨areaIndex (0,1,7),true,(89583/500000)⟩⟩,
   .regular ⟨.polynomial 65,[12, 237, 242, 19, 21, 76, 56],⟨areaIndex (4,7,8),true,(70073/500000)⟩⟩, .regular ⟨.polynomial 47,[29, 270, 268, 48, 204, 38, 232],⟨areaIndex (3,5,7),true,(156931/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[240, 9, 17, 239, 247, 237, 56],⟨areaIndex (5,8,9),true,(70827/500000)⟩⟩, .regular ⟨.polynomial 49,[19, 54, 32, 245, 21, 2, 62],⟨areaIndex (1,7,8),true,(28331/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(28331/250000)⟩, ⟨areaIndex (5,8,9),true,(70827/500000)⟩, ⟨areaIndex (3,5,7),true,(156931/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(70073/500000)⟩, ⟨areaIndex (0,1,7),true,(89583/500000)⟩, ⟨areaIndex (1,3,7),true,(63587/500000)⟩,
   ⟨areaIndex (2,5,7),true,(5691/31250)⟩, ⟨areaIndex (0,4,7),true,(108161/500000)⟩, ⟨areaIndex (3,8,9),true,(20987/125000)⟩,
   ⟨areaIndex (4,8,9),true,(104803/500000)⟩, ⟨areaIndex (3,4,8),true,(7633/50000)⟩, ⟨areaIndex (2,5,8),true,(50717/250000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 50,[15, 237, 242, 246, 249, 3, 64],⟨areaIndex (3,7,8),true,(29901/250000)⟩⟩, .regular ⟨.polynomial 51,[16, 238, 11, 51, 26, 55, 38],⟨areaIndex (4,7,9),true,(78301/500000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 9, 256],⟨areaIndex (0,1,4),true,(61061/125000)⟩⟩, .regular ⟨.polynomial 53,[24, 276, 54],⟨areaIndex (0,2,3),true,(203337/500000)⟩⟩,
   .regular ⟨.polynomial 66,[25, 11, 20],⟨areaIndex (0,2,4),true,(514157/1000000)⟩⟩, .regular ⟨.polynomial 72,[275, 18, 244],⟨areaIndex (0,4,5),true,(28169/100000)⟩⟩,
   .regular ⟨.polynomial 54,[57, 12, 8],⟨areaIndex (2,3,5),true,(96453/200000)⟩⟩, .regular ⟨.polynomial 68,[58, 253, 6],⟨areaIndex (2,3,8),true,(177913/500000)⟩⟩,
   .regular ⟨.polynomial 12,[24, 254, 11],⟨areaIndex (2,4,8),true,(360529/1000000)⟩⟩, .regular ⟨.polynomial 13,[19, 250, 248],⟨areaIndex (3,4,5),true,(16933/50000)⟩⟩,
   .regular ⟨.polynomial 55,[249, 19, 11],⟨areaIndex (4,5,9),true,(22213/50000)⟩⟩, .regular ⟨.polynomial 14,[29],⟨areaIndex (0,1,3),false,(756839/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(756839/1000000)⟩, ⟨areaIndex (4,5,9),true,(22213/50000)⟩, ⟨areaIndex (3,4,5),true,(16933/50000)⟩,
   ⟨areaIndex (2,4,8),true,(360529/1000000)⟩, ⟨areaIndex (2,3,8),true,(177913/500000)⟩, ⟨areaIndex (2,3,5),true,(96453/200000)⟩,
   ⟨areaIndex (0,4,5),true,(28169/100000)⟩, ⟨areaIndex (0,2,4),true,(514157/1000000)⟩, ⟨areaIndex (0,2,3),true,(203337/500000)⟩,
   ⟨areaIndex (0,1,4),true,(61061/125000)⟩, ⟨areaIndex (4,7,9),true,(78301/500000)⟩, ⟨areaIndex (3,7,8),true,(29901/250000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 15,[44],⟨areaIndex (2,4,9),false,(11797/40000)⟩⟩, .regular ⟨.polynomial 15,[32],⟨areaIndex (2,4,5),false,(843361/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[3],⟨areaIndex (2,5,9),false,(27787/50000)⟩⟩, .regular ⟨.polynomial 20,[9],⟨areaIndex (0,2,5),true,(28169/100000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (2,3,5),false,(33067/50000)⟩⟩, .regular ⟨.polynomial 21,[10],⟨areaIndex (3,4,5),false,(103547/200000)⟩⟩,
   .regular ⟨.polynomial 22,[50],⟨areaIndex (2,3,4),false,(11797/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[7, 24, 292, 23, 13, 52, 9],⟨areaIndex (4,5,7),true,(10903/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[8, 25, 293, 24, 33, 32, 261],⟨areaIndex (5,7,8),true,(26967/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[256, 37, 28, 42, 50, 270, 263],⟨areaIndex (3,7,9),true,(124109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[255, 20, 288, 29, 301, 42, 282],⟨areaIndex (1,2,7),true,(24439/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[254, 3, 65, 277, 43, 55],⟨areaIndex (2,4,7),true,(129001/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(129001/1000000)⟩, ⟨areaIndex (1,2,7),true,(24439/250000)⟩, ⟨areaIndex (3,7,9),true,(124109/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(26967/250000)⟩, ⟨areaIndex (4,5,7),true,(10903/31250)⟩, ⟨areaIndex (2,3,4),false,(11797/40000)⟩,
   ⟨areaIndex (3,4,5),false,(103547/200000)⟩, ⟨areaIndex (2,3,5),false,(33067/50000)⟩, ⟨areaIndex (0,2,5),true,(28169/100000)⟩,
   ⟨areaIndex (2,5,9),false,(27787/50000)⟩, ⟨areaIndex (2,4,5),false,(843361/1000000)⟩, ⟨areaIndex (2,4,9),false,(11797/40000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,8), 7,2,3, false⟩,[62, 27, 24, 278, 289, 39, 16],⟨areaIndex (2,3,7),true,(74459/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[63, 28, 25, 279, 285, 44, 49],⟨areaIndex (2,7,9),true,(145591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[63, 25, 272, 1, 22, 65],⟨areaIndex (0,2,7),true,(88047/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[13, 7, 33, 3, 13],⟨areaIndex (4,5,7),false,(66531/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 267, 39, 19, 12, 22],⟨areaIndex (0,5,8),true,(49411/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[15, 268, 40, 20, 15],⟨areaIndex (2,5,8),false,(48729/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[16, 269, 41, 21, 17, 15],⟨areaIndex (2,8,9),false,(431719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[17, 270, 42, 22, 46, 21],⟨areaIndex (3,4,8),true,(40299/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[68, 35, 278, 8, 311, 29, 72],⟨areaIndex (0,1,7),true,(2932/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[69, 36, 279, 9, 17, 27, 4],⟨areaIndex (0,5,7),true,(2783/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[70, 37, 280, 10, 56, 67, 46],⟨areaIndex (1,5,7),true,(120843/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[4, 272, 9, 281, 50, 3, 277],⟨areaIndex (3,4,7),true,(25609/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(25609/200000)⟩, ⟨areaIndex (1,5,7),true,(120843/500000)⟩, ⟨areaIndex (0,5,7),true,(2783/15625)⟩,
   ⟨areaIndex (0,1,7),true,(2932/15625)⟩, ⟨areaIndex (3,4,8),true,(40299/250000)⟩, ⟨areaIndex (2,8,9),false,(431719/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(48729/125000)⟩, ⟨areaIndex (0,5,8),true,(49411/500000)⟩, ⟨areaIndex (4,5,7),false,(66531/125000)⟩,
   ⟨areaIndex (0,2,7),true,(88047/500000)⟩, ⟨areaIndex (2,7,9),true,(145591/1000000)⟩, ⟨areaIndex (2,3,7),true,(74459/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[18, 275, 277, 4, 32, 31, 20],⟨areaIndex (0,2,8),true,(172949/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, true⟩,[19, 276, 278, 5, 54, 268],⟨areaIndex (1,4,8),false,(133609/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[20, 277, 279, 6, 19, 21],⟨areaIndex (2,3,8),false,(238363/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[21, 278, 280, 7, 54, 25],⟨areaIndex (2,4,8),false,(513627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[22, 279, 281, 8, 33, 72],⟨areaIndex (2,5,8),true,(1333/6250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[13, 20, 44, 280, 61, 63, 18],⟨areaIndex (1,2,8),true,(4407/40000)⟩⟩,
   .regular ⟨.polynomial 23,[42, 21],⟨areaIndex (1,4,5),true,(364021/500000)⟩⟩, .regular ⟨.polynomial 24,[289, 22],⟨areaIndex (2,4,5),true,(353859/500000)⟩⟩,
   .regular ⟨.polynomial 57,[11, 51, 298],⟨areaIndex (0,1,4),true,(49697/100000)⟩⟩, .regular ⟨.polynomial 26,[18, 318, 20],⟨areaIndex (0,2,3),true,(104503/250000)⟩⟩,
   .regular ⟨.polynomial 27,[319, 312, 24],⟨areaIndex (0,3,9),true,(310109/1000000)⟩⟩, .regular ⟨.polynomial 73,[317, 18, 286],⟨areaIndex (0,4,5),true,(142411/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(142411/500000)⟩, ⟨areaIndex (0,3,9),true,(310109/1000000)⟩, ⟨areaIndex (0,2,3),true,(104503/250000)⟩,
   ⟨areaIndex (0,1,4),true,(49697/100000)⟩, ⟨areaIndex (2,4,5),true,(353859/500000)⟩, ⟨areaIndex (1,4,5),true,(364021/500000)⟩,
   ⟨areaIndex (1,2,8),true,(4407/40000)⟩, ⟨areaIndex (2,5,8),true,(1333/6250)⟩, ⟨areaIndex (2,4,8),false,(513627/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(238363/500000)⟩, ⟨areaIndex (1,4,8),false,(133609/250000)⟩, ⟨areaIndex (0,2,8),true,(172949/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 58,[53, 13, 50],⟨areaIndex (1,3,5),true,(525791/1000000)⟩⟩, .regular ⟨.polynomial 59,[24, 55, 51],⟨areaIndex (2,3,5),true,(487961/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[25, 296, 49],⟨areaIndex (2,3,8),true,(180761/500000)⟩⟩, .regular ⟨.polynomial 30,[27, 297, 54],⟨areaIndex (2,4,8),true,(362147/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[298, 26, 289],⟨areaIndex (2,8,9),true,(331591/1000000)⟩⟩, .regular ⟨.polynomial 32,[21, 294, 292],⟨areaIndex (3,4,5),true,(86799/250000)⟩⟩,
   .regular ⟨.polynomial 33,[333, 10, 38, 74, 289],⟨areaIndex (1,2,5),true,(118759/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 301, 18, 30, 16],⟨areaIndex (0,2,7),true,(47399/250000)⟩⟩,
   .regular ⟨.polynomial 74,[14, 305, 316, 5, 25],⟨areaIndex (1,2,3),true,(101611/1000000)⟩⟩, .regular ⟨.polynomial 60,[2, 76, 317, 13, 42],⟨areaIndex (1,2,4),true,(30381/200000)⟩⟩,
   .regular ⟨.polynomial 37,[73, 5, 307, 6, 19],⟨areaIndex (2,4,9),true,(174233/1000000)⟩⟩, .regular ⟨.polynomial 75,[15, 6, 46, 29, 19],⟨areaIndex (2,5,9),true,(233051/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(233051/1000000)⟩, ⟨areaIndex (2,4,9),true,(174233/1000000)⟩, ⟨areaIndex (1,2,4),true,(30381/200000)⟩,
   ⟨areaIndex (1,2,3),true,(101611/1000000)⟩, ⟨areaIndex (0,2,7),true,(47399/250000)⟩, ⟨areaIndex (1,2,5),true,(118759/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(86799/250000)⟩, ⟨areaIndex (2,8,9),true,(331591/1000000)⟩, ⟨areaIndex (2,4,8),true,(362147/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(180761/500000)⟩, ⟨areaIndex (2,3,5),true,(487961/1000000)⟩, ⟨areaIndex (1,3,5),true,(525791/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 69,[14, 6, 74, 75, 43],⟨areaIndex (0,3,4),true,(55553/200000)⟩⟩, .regular ⟨.polynomial 70,[3, 7, 18, 76, 47],⟨areaIndex (1,3,4),true,(23887/125000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 42, 316, 18, 293],⟨areaIndex (2,4,7),true,(134777/1000000)⟩⟩, .regular ⟨.polynomial 39,[19, 305, 4, 9, 274],⟨areaIndex (2,3,4),true,(40117/250000)⟩⟩,
   .regular ⟨.polynomial 62,[48, 10, 16, 14, 50],⟨areaIndex (0,3,5),true,(280761/1000000)⟩⟩, .regular ⟨.polynomial 71,[49, 304, 17, 24, 51],⟨areaIndex (0,5,8),true,(25773/250000)⟩⟩,
   .regular ⟨.polynomial 4,[17, 305, 23, 307, 48],⟨areaIndex (1,5,8),true,(28153/125000)⟩⟩, .regular ⟨.polynomial 5,[17, 306, 23, 308, 49],⟨areaIndex (2,5,8),true,(107389/500000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 307, 16, 309, 38],⟨areaIndex (3,4,8),true,(172641/1000000)⟩⟩, .regular ⟨.polynomial 41,[17, 77, 16, 0, 30],⟨areaIndex (4,8,9),true,(30953/125000)⟩⟩,
   .regular ⟨.polynomial 63,[319, 0, 17, 312, 57],⟨areaIndex (3,8,9),true,(91323/500000)⟩⟩, .regular ⟨.polynomial 6,[7, 37, 17, 15, 27, 344, 54],⟨areaIndex (0,4,7),true,(121137/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(121137/500000)⟩, ⟨areaIndex (3,8,9),true,(91323/500000)⟩, ⟨areaIndex (4,8,9),true,(30953/125000)⟩,
   ⟨areaIndex (3,4,8),true,(172641/1000000)⟩, ⟨areaIndex (2,5,8),true,(107389/500000)⟩, ⟨areaIndex (1,5,8),true,(28153/125000)⟩,
   ⟨areaIndex (0,5,8),true,(25773/250000)⟩, ⟨areaIndex (0,3,5),true,(280761/1000000)⟩, ⟨areaIndex (2,3,4),true,(40117/250000)⟩,
   ⟨areaIndex (2,4,7),true,(134777/1000000)⟩, ⟨areaIndex (1,3,4),true,(23887/125000)⟩, ⟨areaIndex (0,3,4),true,(55553/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 76,[313, 16, 4, 345, 21, 38, 55],⟨areaIndex (0,7,8),true,(154229/1000000)⟩⟩, .regular ⟨.polynomial 77,[319, 28, 0, 15, 36, 327, 35],⟨areaIndex (0,2,7),true,(190509/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[9, 328, 40, 12, 347, 31, 310],⟨areaIndex (3,5,7),true,(80997/500000)⟩⟩, .regular ⟨.polynomial 42,[54, 17, 321, 32, 7, 329, 37],⟨areaIndex (2,5,7),true,(48681/250000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 41, 22, 53, 26, 330, 62],⟨areaIndex (1,3,7),true,(140039/1000000)⟩⟩, .regular ⟨.polynomial 64,[32, 323, 331, 40, 5, 35, 37],⟨areaIndex (0,1,7),true,(102291/500000)⟩⟩,
   .regular ⟨.polynomial 7,[35, 324, 58, 36, 332, 10, 38],⟨areaIndex (1,5,7),true,(245551/1000000)⟩⟩, .regular ⟨.polynomial 65,[16, 320, 325, 25, 27, 4, 62],⟨areaIndex (4,7,8),true,(39121/250000)⟩⟩,
   .regular ⟨.polynomial 47,[36, 353, 32, 55, 64, 44, 315],⟨areaIndex (3,5,7),true,(81843/500000)⟩⟩, .regular ⟨.polynomial 48,[323, 13, 22, 322, 330, 320, 62],⟨areaIndex (5,8,9),true,(75997/500000)⟩⟩,
   .regular ⟨.polynomial 49,[24, 61, 39, 328, 27, 2, 68],⟨areaIndex (1,7,8),true,(121747/1000000)⟩⟩, .regular ⟨.polynomial 50,[19, 320, 325, 329, 332, 3, 70],⟨areaIndex (3,7,8),true,(129271/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(129271/1000000)⟩, ⟨areaIndex (1,7,8),true,(121747/1000000)⟩, ⟨areaIndex (5,8,9),true,(75997/500000)⟩,
   ⟨areaIndex (3,5,7),true,(81843/500000)⟩, ⟨areaIndex (4,7,8),true,(39121/250000)⟩, ⟨areaIndex (1,5,7),true,(245551/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(102291/500000)⟩, ⟨areaIndex (1,3,7),true,(140039/1000000)⟩, ⟨areaIndex (2,5,7),true,(48681/250000)⟩,
   ⟨areaIndex (3,5,7),true,(80997/500000)⟩, ⟨areaIndex (0,2,7),true,(190509/1000000)⟩, ⟨areaIndex (0,7,8),true,(154229/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 51,[20, 321, 15, 58, 32, 62, 45],⟨areaIndex (4,7,9),true,(44577/250000)⟩⟩, .regular ⟨.polynomial 53,[11, 358, 60],⟨areaIndex (0,2,3),true,(432427/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[12, 14, 23],⟨areaIndex (0,2,4),true,(14189/25000)⟩⟩, .regular ⟨.polynomial 72,[357, 21, 326],⟨areaIndex (0,4,5),true,(72273/250000)⟩⟩,
   .regular ⟨.polynomial 54,[63, 12, 7],⟨areaIndex (2,3,5),true,(7927/15625)⟩⟩, .regular ⟨.polynomial 68,[64, 335, 5],⟨areaIndex (2,3,8),true,(371189/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[27, 336, 10],⟨areaIndex (2,4,8),true,(384261/1000000)⟩⟩, .regular ⟨.polynomial 13,[22, 332, 330],⟨areaIndex (3,4,5),true,(358641/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[331, 22, 10],⟨areaIndex (4,5,9),true,(246309/500000)⟩⟩, .regular ⟨.polynomial 14,[32],⟨areaIndex (0,1,3),false,(144447/200000)⟩⟩,
   .regular ⟨.polynomial 15,[50],⟨areaIndex (2,4,9),false,(146141/500000)⟩⟩, .regular ⟨.polynomial 15,[36],⟨areaIndex (2,4,5),false,(825767/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(825767/1000000)⟩, ⟨areaIndex (2,4,9),false,(146141/500000)⟩, ⟨areaIndex (0,1,3),false,(144447/200000)⟩,
   ⟨areaIndex (4,5,9),true,(246309/500000)⟩, ⟨areaIndex (3,4,5),true,(358641/1000000)⟩, ⟨areaIndex (2,4,8),true,(384261/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(371189/1000000)⟩, ⟨areaIndex (2,3,5),true,(7927/15625)⟩, ⟨areaIndex (0,4,5),true,(72273/250000)⟩,
   ⟨areaIndex (0,2,4),true,(14189/25000)⟩, ⟨areaIndex (0,2,3),true,(432427/1000000)⟩, ⟨areaIndex (4,7,9),true,(44577/250000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 56,[3],⟨areaIndex (2,5,9),false,(253691/500000)⟩⟩, .regular ⟨.polynomial 56,[37],⟨areaIndex (4,5,9),false,(766949/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10],⟨areaIndex (0,2,5),true,(72273/250000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (2,3,5),false,(641359/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[11],⟨areaIndex (3,4,5),false,(7698/15625)⟩⟩, .regular ⟨.polynomial 22,[57],⟨areaIndex (2,3,4),false,(146141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[8, 25, 375, 24, 14, 59, 10],⟨areaIndex (4,5,7),true,(182657/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[9, 26, 376, 25, 37, 36, 344],⟨areaIndex (5,7,8),true,(55991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[339, 41, 32, 30, 57, 353, 346],⟨areaIndex (3,7,9),true,(126191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[338, 20, 371, 33, 384, 47, 365],⟨areaIndex (1,2,7),true,(12403/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[337, 3, 27, 360, 48, 62],⟨areaIndex (2,4,7),true,(68803/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,3, false⟩,[69, 27, 24, 361, 50, 43, 17],⟨areaIndex (2,3,7),true,(161929/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(161929/1000000)⟩, ⟨areaIndex (2,4,7),true,(68803/500000)⟩, ⟨areaIndex (1,2,7),true,(12403/125000)⟩,
   ⟨areaIndex (3,7,9),true,(126191/1000000)⟩, ⟨areaIndex (5,7,8),true,(55991/500000)⟩, ⟨areaIndex (4,5,7),true,(182657/500000)⟩,
   ⟨areaIndex (2,3,4),false,(146141/500000)⟩, ⟨areaIndex (3,4,5),false,(7698/15625)⟩, ⟨areaIndex (2,3,5),false,(641359/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(72273/250000)⟩, ⟨areaIndex (4,5,9),false,(766949/1000000)⟩, ⟨areaIndex (2,5,9),false,(253691/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[70, 28, 25, 362, 368, 49, 55],⟨areaIndex (2,7,9),true,(153023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[9, 28, 33, 1, 23, 10],⟨areaIndex (0,2,7),true,(204279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 349, 42, 19, 11, 22],⟨areaIndex (0,5,8),true,(107749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[15, 350, 43, 20, 15],⟨areaIndex (2,5,8),false,(174253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[16, 351, 44, 21, 17, 15],⟨areaIndex (2,8,9),false,(394293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[17, 352, 45, 22, 49, 21],⟨areaIndex (3,4,8),true,(184961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[18, 353, 46, 23, 55, 21],⟨areaIndex (4,8,9),true,(31107/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[75, 35, 361, 8, 15, 23, 356],⟨areaIndex (3,5,7),false,(4118/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,8, false⟩,[3, 353, 7, 362, 26, 45],⟨areaIndex (3,7,8),true,(13063/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[16, 356, 358, 3, 31, 30, 18],⟨areaIndex (0,2,8),true,(184357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, true⟩,[17, 357, 359, 4, 56, 349],⟨areaIndex (1,4,8),false,(12817/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[18, 358, 360, 5, 17, 19],⟨areaIndex (2,3,8),false,(227199/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(227199/500000)⟩, ⟨areaIndex (1,4,8),false,(12817/25000)⟩, ⟨areaIndex (0,2,8),true,(184357/500000)⟩,
   ⟨areaIndex (3,7,8),true,(13063/100000)⟩, ⟨areaIndex (3,5,7),false,(4118/15625)⟩, ⟨areaIndex (4,8,9),true,(31107/125000)⟩,
   ⟨areaIndex (3,4,8),true,(184961/1000000)⟩, ⟨areaIndex (2,8,9),false,(394293/1000000)⟩, ⟨areaIndex (2,5,8),false,(174253/500000)⟩,
   ⟨areaIndex (0,5,8),true,(107749/1000000)⟩, ⟨areaIndex (0,2,7),true,(204279/1000000)⟩, ⟨areaIndex (2,7,9),true,(153023/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[19, 359, 361, 6, 56, 24],⟨areaIndex (2,4,8),false,(241861/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[20, 360, 362, 7, 32, 77],⟨areaIndex (2,5,8),true,(2867/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,4, true⟩,[21, 361, 363, 8, 21],⟨areaIndex (3,4,8),false,(19167/62500)⟩⟩, .regular ⟨.polynomial 23,[40, 19],⟨areaIndex (1,4,5),true,(740579/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[370, 20],⟨areaIndex (2,4,5),true,(88979/125000)⟩⟩, .regular ⟨.polynomial 26,[15, 398, 17],⟨areaIndex (0,2,3),true,(57401/125000)⟩⟩,
   .regular ⟨.polynomial 73,[396, 15, 365],⟨areaIndex (0,4,5),true,(293749/1000000)⟩⟩, .regular ⟨.polynomial 59,[19, 51, 46],⟨areaIndex (2,3,5),true,(520339/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[20, 374, 11],⟨areaIndex (2,3,8),true,(385559/1000000)⟩⟩, .regular ⟨.polynomial 29,[9, 21, 375],⟨areaIndex (3,7,8),false,(199469/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 376, 50],⟨areaIndex (2,4,8),true,(38709/100000)⟩⟩, .regular ⟨.polynomial 31,[377, 22, 368],⟨areaIndex (2,8,9),true,(339023/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(339023/1000000)⟩, ⟨areaIndex (2,4,8),true,(38709/100000)⟩, ⟨areaIndex (3,7,8),false,(199469/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(385559/1000000)⟩, ⟨areaIndex (2,3,5),true,(520339/1000000)⟩, ⟨areaIndex (0,4,5),true,(293749/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(57401/125000)⟩, ⟨areaIndex (2,4,5),true,(88979/125000)⟩, ⟨areaIndex (1,4,5),true,(740579/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(19167/62500)⟩, ⟨areaIndex (2,5,8),true,(2867/12500)⟩, ⟨areaIndex (2,4,8),false,(241861/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 32,[18, 373, 371],⟨areaIndex (3,4,5),true,(370961/1000000)⟩⟩, .regular ⟨.polynomial 79,[372, 18, 51],⟨areaIndex (4,5,9),true,(9877/20000)⟩⟩,
   .regular ⟨.polynomial 33,[413, 9, 35, 76, 369],⟨areaIndex (1,2,5),true,(62453/500000)⟩⟩, .regular ⟨.polynomial 35,[9, 381, 17, 27, 15],⟨areaIndex (0,2,7),true,(225379/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[1, 77, 396, 11, 39],⟨areaIndex (1,2,4),true,(86683/500000)⟩⟩, .regular ⟨.polynomial 80,[2, 5, 397, 15, 40],⟨areaIndex (1,2,8),true,(251/2000)⟩⟩,
   .regular ⟨.polynomial 37,[74, 6, 387, 7, 18],⟨areaIndex (2,4,9),true,(49737/250000)⟩⟩, .regular ⟨.polynomial 37,[19, 44, 388, 8, 7],⟨areaIndex (2,3,4),false,(57113/200000)⟩⟩,
   .regular ⟨.polynomial 81,[15, 386, 33, 18, 19],⟨areaIndex (2,5,7),true,(202103/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 383, 390, 27, 1],⟨areaIndex (3,8,9),true,(185801/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 39, 396, 17, 373],⟨areaIndex (2,4,7),true,(146933/1000000)⟩⟩, .regular ⟨.polynomial 82,[6, 9, 19, 4, 47],⟨areaIndex (1,4,9),true,(56421/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(56421/200000)⟩, ⟨areaIndex (2,4,7),true,(146933/1000000)⟩, ⟨areaIndex (3,8,9),true,(185801/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(202103/1000000)⟩, ⟨areaIndex (2,3,4),false,(57113/200000)⟩, ⟨areaIndex (2,4,9),true,(49737/250000)⟩,
   ⟨areaIndex (1,2,8),true,(251/2000)⟩, ⟨areaIndex (1,2,4),true,(86683/500000)⟩, ⟨areaIndex (0,2,7),true,(225379/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(62453/500000)⟩, ⟨areaIndex (4,5,9),true,(9877/20000)⟩, ⟨areaIndex (3,4,5),true,(370961/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 61,[20, 386, 0, 11, 46],⟨areaIndex (1,3,4),true,(56563/250000)⟩⟩, .regular ⟨.polynomial 39,[20, 387, 6, 12, 47],⟨areaIndex (2,3,4),true,(11409/62500)⟩⟩,
   .regular ⟨.polynomial 62,[47, 13, 19, 18, 50],⟨areaIndex (0,3,5),true,(39371/125000)⟩⟩, .regular ⟨.polynomial 83,[48, 44, 20, 6, 51],⟨areaIndex (0,5,7),true,(99893/500000)⟩⟩,
   .regular ⟨.polynomial 5,[20, 387, 23, 389, 47],⟨areaIndex (2,5,8),true,(14537/62500)⟩⟩, .regular ⟨.polynomial 84,[31, 388, 419, 0, 28],⟨areaIndex (0,5,8),true,(57803/500000)⟩⟩,
   .regular ⟨.polynomial 40,[21, 389, 19, 391, 27],⟨areaIndex (2,5,8),true,(23431/100000)⟩⟩, .regular ⟨.polynomial 40,[22, 390, 20, 392, 39],⟨areaIndex (3,4,8),true,(206183/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[21, 10, 20, 0, 32],⟨areaIndex (4,8,9),true,(31211/100000)⟩⟩, .regular ⟨.polynomial 6,[7, 5, 20, 17, 28, 426, 53],⟨areaIndex (0,4,7),true,(7261/25000)⟩⟩,
   .regular ⟨.polynomial 78,[7, 408, 6, 9, 427, 30, 390],⟨areaIndex (3,5,7),true,(181649/1000000)⟩⟩, .regular ⟨.polynomial 78,[8, 409, 7, 10, 428, 31, 39],⟨areaIndex (0,1,4),true,(543983/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(543983/1000000)⟩, ⟨areaIndex (3,5,7),true,(181649/1000000)⟩, ⟨areaIndex (0,4,7),true,(7261/25000)⟩,
   ⟨areaIndex (4,8,9),true,(31211/100000)⟩, ⟨areaIndex (3,4,8),true,(206183/1000000)⟩, ⟨areaIndex (2,5,8),true,(23431/100000)⟩,
   ⟨areaIndex (0,5,8),true,(57803/500000)⟩, ⟨areaIndex (2,5,8),true,(14537/62500)⟩, ⟨areaIndex (0,5,7),true,(99893/500000)⟩,
   ⟨areaIndex (0,3,5),true,(39371/125000)⟩, ⟨areaIndex (2,3,4),true,(11409/62500)⟩, ⟨areaIndex (1,3,4),true,(56563/250000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 42,[52, 19, 402, 32, 5, 410, 37],⟨areaIndex (2,5,7),true,(26839/125000)⟩⟩, .regular ⟨.polynomial 85,[11, 74, 5, 51, 28, 411, 36],⟨areaIndex (1,3,7),true,(40591/250000)⟩⟩,
   .regular ⟨.polynomial 64,[2, 404, 412, 40, 4, 20, 37],⟨areaIndex (0,1,7),true,(62707/250000)⟩⟩, .regular ⟨.polynomial 86,[405, 401, 396, 13, 50, 7, 46],⟨areaIndex (3,4,7),true,(145009/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[17, 401, 406, 27, 29, 5, 60],⟨areaIndex (4,7,8),true,(18473/100000)⟩⟩, .regular ⟨.polynomial 47,[36, 434, 34, 53, 62, 1, 45],⟨areaIndex (0,2,4),true,(73841/125000)⟩⟩,
   .regular ⟨.polynomial 87,[36, 401, 16, 12, 0, 403, 50],⟨areaIndex (0,3,4),true,(85183/250000)⟩⟩, .regular ⟨.polynomial 48,[405, 12, 24, 404, 412, 402, 23],⟨areaIndex (5,8,9),true,(85693/500000)⟩⟩,
   .regular ⟨.polynomial 49,[27, 60, 40, 410, 29, 3, 68],⟨areaIndex (1,7,8),true,(67429/500000)⟩⟩, .regular ⟨.polynomial 50,[19, 402, 407, 411, 414, 4, 35],⟨areaIndex (2,4,9),true,(214597/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[20, 403, 14, 57, 35, 61, 46],⟨areaIndex (4,7,9),true,(214293/1000000)⟩⟩, .regular ⟨.polynomial 72,[437, 17, 406],⟨areaIndex (0,4,5),true,(150803/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(150803/500000)⟩, ⟨areaIndex (4,7,9),true,(214293/1000000)⟩, ⟨areaIndex (2,4,9),true,(214597/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(67429/500000)⟩, ⟨areaIndex (5,8,9),true,(85693/500000)⟩, ⟨areaIndex (0,3,4),true,(85183/250000)⟩,
   ⟨areaIndex (0,2,4),true,(73841/125000)⟩, ⟨areaIndex (4,7,8),true,(18473/100000)⟩, ⟨areaIndex (3,4,7),true,(145009/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(62707/250000)⟩, ⟨areaIndex (1,3,7),true,(40591/250000)⟩, ⟨areaIndex (2,5,7),true,(26839/125000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 88,[25, 11, 65],⟨areaIndex (2,4,5),true,(726959/1000000)⟩⟩, .regular ⟨.polynomial 13,[17, 410, 408],⟨areaIndex (3,4,5),true,(392183/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[409, 17, 6],⟨areaIndex (4,5,9),true,(36031/62500)⟩⟩, .regular ⟨.polynomial 14,[8],⟨areaIndex (0,1,3),false,(164817/250000)⟩⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (2,4,9),false,(273041/1000000)⟩⟩, .regular ⟨.polynomial 15,[7],⟨areaIndex (2,4,5),false,(785403/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[3],⟨areaIndex (2,5,9),false,(26469/62500)⟩⟩, .support 89 ⟨areaIndex (4,7,9), areaIndex (2,4,9), areaIndex (2,4,7), (1023/1000)⟩ [8, 2] ⟨areaIndex (2,4,7),true,(157097/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[4, 18, 449, 17, 8, 52, 6],⟨areaIndex (4,5,7),true,(397991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[58, 16, 12, 431, 437, 11, 45],⟨areaIndex (2,7,9),true,(84807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, true⟩,[4, 1, 21, 2, 5, 3],⟨areaIndex (2,7,9),false,(167767/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,7,9),false,(167767/1000000)⟩, ⟨areaIndex (2,7,9),true,(84807/500000)⟩, ⟨areaIndex (4,5,7),true,(397991/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(157097/1000000)⟩, ⟨areaIndex (2,5,9),false,(26469/62500)⟩, ⟨areaIndex (2,4,5),false,(785403/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(273041/1000000)⟩, ⟨areaIndex (0,1,3),false,(164817/250000)⟩, ⟨areaIndex (4,5,9),true,(36031/62500)⟩,
   ⟨areaIndex (3,4,5),true,(392183/1000000)⟩, ⟨areaIndex (2,4,5),true,(726959/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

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
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (2,7,9)) (low := (84807/500000))
    (high := (167767/1000000)) hb34
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppppmmpStage0
