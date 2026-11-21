module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmppppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((2917/15625),(721/1000)), ((114347/1000000),(201211/500000)), ((210977/500000),(881577/1000000)), ((305987/500000),(907/1000)), ((292477/1000000),(812067/1000000)), ((305987/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((27563/62500),(853609/1000000)), ((149707/1000000),(571109/1000000)), ((114347/1000000),(135323/200000)), ((41873/125000),(896367/1000000)), ((71/100),(1)), ((121213/1000000),(591983/1000000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(812757/1000000)⟩, ⟨areaIndex (2,4,9),false,(654694182891/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(695481639/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(953344480101/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(86406132831/100000000000)⟩, ⟨areaIndex (1,4,5),false,(812067/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(989365729/1000000000)⟩, ⟨areaIndex (0,3,5),false,(12708/15625)⟩, ⟨areaIndex (0,2,9),false,(333280380391/500000000000)⟩,
   ⟨areaIndex (0,2,3),false,(442486661/500000000)⟩, ⟨areaIndex (0,1,9),false,(706247293101/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(198962623/250000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(292477/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(305987/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(328601083/1000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(117659089121/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (812757/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (654694182891/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (695481639/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (953344480101/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (86406132831/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (812067/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989365729/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (12708/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (333280380391/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (442486661/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (706247293101/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (198962623/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (292477/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (305987/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (328601083/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (117659089121/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 9 2 3 4 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 9 0 2 4 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 4 0 1 7 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 4 8 1 2 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 7 9 0 1 3 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 7 9 0 2 3 4

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,1,7,9)

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (1,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,3,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,5,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def terms17 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((878787/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,1,9) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,4,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,5,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (2,3,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,5,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (3,5,9) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 7 0 1 3 4

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 4 8 1 3 5 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 5 9 0 1 4 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 7 9 0 1 3 4

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,1,4,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,4,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 2 4 3 5 8 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (3,5,8,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 2 7 1 3 4 5

def clause45 : Clause := [(relation45.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hbox hs,
   clause18_holds S hbox hs,
   clause19_holds S hbox hs,
   clause20_holds S hbox hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[50, 33, 47, 36, 11],⟨areaIndex (1,2,5),true,(20823/200000)⟩⟩, .regular ⟨.polynomial 1,[51, 28, 46, 37, 10],⟨areaIndex (1,2,4),true,(26583/200000)⟩⟩,
   .regular ⟨.polynomial 2,[28, 25, 27, 26, 4],⟨areaIndex (2,5,7),true,(131911/1000000)⟩⟩, .regular ⟨.polynomial 3,[52, 19, 46, 34, 9],⟨areaIndex (0,3,9),true,(145037/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 16, 33, 21, 4],⟨areaIndex (1,5,8),true,(2039/20000)⟩⟩, .regular ⟨.polynomial 5,[31, 17, 27, 22, 5],⟨areaIndex (2,5,8),true,(22267/200000)⟩⟩,
   .regular ⟨.polynomial 6,[33, 43, 29, 2, 31, 45, 14],⟨areaIndex (3,4,7),true,(98089/1000000)⟩⟩, .regular ⟨.polynomial 7,[52, 35, 30, 53, 48, 41, 11],⟨areaIndex (0,2,7),true,(3817/40000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 53, 45, 6, 54, 31, 9],⟨areaIndex (0,1,7),true,(105191/1000000)⟩⟩, .regular ⟨.polynomial 9,[45, 23, 35, 39, 8, 28, 15],⟨areaIndex (2,4,8),true,(1582/15625)⟩⟩,
   .regular ⟨.polynomial 10,[43, 47, 53, 38, 57, 25, 21],⟨areaIndex (5,7,9),true,(114983/1000000)⟩⟩, .regular ⟨.polynomial 11,[38, 48, 55, 32, 56, 26, 20],⟨areaIndex (4,7,9),true,(93171/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(93171/1000000)⟩, ⟨areaIndex (5,7,9),true,(114983/1000000)⟩, ⟨areaIndex (2,4,8),true,(1582/15625)⟩,
   ⟨areaIndex (0,1,7),true,(105191/1000000)⟩, ⟨areaIndex (0,2,7),true,(3817/40000)⟩, ⟨areaIndex (3,4,7),true,(98089/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(22267/200000)⟩, ⟨areaIndex (1,5,8),true,(2039/20000)⟩, ⟨areaIndex (0,3,9),true,(145037/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(131911/1000000)⟩, ⟨areaIndex (1,2,4),true,(26583/200000)⟩, ⟨areaIndex (1,2,5),true,(20823/200000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[3, 49, 40],⟨areaIndex (0,1,9),true,(291191/1000000)⟩⟩, .regular ⟨.polynomial 13,[43, 8, 27],⟨areaIndex (1,4,5),true,(5759/20000)⟩⟩,
   .regular ⟨.polynomial 14,[39, 37, 7],⟨areaIndex (2,3,4),true,(284089/1000000)⟩⟩, .regular ⟨.polynomial 15,[5, 9, 29],⟨areaIndex (2,4,5),true,(305583/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 37, 5],⟨areaIndex (2,5,9),true,(169947/500000)⟩⟩, .regular ⟨.polynomial 17,[61],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 18,[66],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 19,[2],⟨areaIndex (4,5,9),false,(330053/500000)⟩⟩,
   .regular ⟨.polynomial 20,[40],⟨areaIndex (3,5,9),false,(785787/1000000)⟩⟩, .regular ⟨.polynomial 21,[57],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 22,[42],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 23,[7],⟨areaIndex (2,3,4),false,(694417/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(694417/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),false,(785787/1000000)⟩, ⟨areaIndex (4,5,9),false,(330053/500000)⟩, ⟨areaIndex (1,3,4),false,(721/1000)⟩,
   ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (2,5,9),true,(169947/500000)⟩, ⟨areaIndex (2,4,5),true,(305583/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(284089/1000000)⟩, ⟨areaIndex (1,4,5),true,(5759/20000)⟩, ⟨areaIndex (0,1,9),true,(291191/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[32, 45, 61, 16, 68, 9, 42],⟨areaIndex (3,4,7),true,(36403/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[33, 46, 62, 17, 68, 51, 41],⟨areaIndex (3,5,7),true,(336901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[34, 47, 63, 18, 64, 20, 38],⟨areaIndex (5,7,8),true,(47779/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[32, 41, 22, 57, 63, 12, 53],⟨areaIndex (2,3,8),true,(65433/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[33, 42, 23, 58, 63, 51, 25],⟨areaIndex (2,7,8),true,(6091/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[34, 43, 24, 59, 61, 4, 3],⟨areaIndex (3,7,8),true,(127537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[35, 44, 25, 60, 61, 48, 46],⟨areaIndex (3,8,9),true,(67801/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 6, 54, 56, 9, 64, 17],⟨areaIndex (1,5,7),true,(40599/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 7, 55, 57, 58, 16],⟨areaIndex (2,5,7),true,(133869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 8, 56, 58, 10, 53],⟨areaIndex (3,5,7),false,(130321/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[35, 22, 55, 57, 84, 82, 21],⟨areaIndex (0,1,7),true,(73787/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 8, 5, 52, 68, 3],⟨areaIndex (1,5,8),true,(136101/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(136101/1000000)⟩, ⟨areaIndex (0,1,7),true,(73787/500000)⟩, ⟨areaIndex (3,5,7),false,(130321/200000)⟩,
   ⟨areaIndex (2,5,7),true,(133869/1000000)⟩, ⟨areaIndex (1,5,7),true,(40599/125000)⟩, ⟨areaIndex (3,8,9),true,(67801/500000)⟩,
   ⟨areaIndex (3,7,8),true,(127537/1000000)⟩, ⟨areaIndex (2,7,8),true,(6091/62500)⟩, ⟨areaIndex (2,3,8),true,(65433/200000)⟩,
   ⟨areaIndex (5,7,8),true,(47779/500000)⟩, ⟨areaIndex (3,5,7),true,(336901/1000000)⟩, ⟨areaIndex (3,4,7),true,(36403/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[15, 48, 5, 53, 62, 19],⟨areaIndex (2,5,8),true,(30591/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[17, 49, 50, 51, 85, 84, 24],⟨areaIndex (0,1,8),true,(147127/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 11],⟨areaIndex (2,3,5),true,(87483/125000)⟩⟩, .regular ⟨.polynomial 25,[1, 79, 69],⟨areaIndex (0,1,4),true,(333127/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 77, 68],⟨areaIndex (0,1,9),true,(166787/500000)⟩⟩, .regular ⟨.polynomial 27,[71, 5, 55],⟨areaIndex (1,4,5),true,(322101/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 70, 31],⟨areaIndex (1,5,9),true,(21311/40000)⟩⟩, .regular ⟨.polynomial 29,[68, 66, 18],⟨areaIndex (2,3,4),true,(82903/250000)⟩⟩,
   .regular ⟨.polynomial 30,[34, 7, 58],⟨areaIndex (2,4,5),true,(79153/250000)⟩⟩, .regular ⟨.polynomial 31,[12, 66, 34],⟨areaIndex (2,5,9),true,(85463/250000)⟩⟩,
   .regular ⟨.polynomial 32,[63, 15, 58],⟨areaIndex (3,5,9),true,(160801/500000)⟩⟩, .regular ⟨.polynomial 33,[94, 78, 6, 80, 50],⟨areaIndex (0,1,3),true,(48269/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(48269/200000)⟩, ⟨areaIndex (3,5,9),true,(160801/500000)⟩, ⟨areaIndex (2,5,9),true,(85463/250000)⟩,
   ⟨areaIndex (2,4,5),true,(79153/250000)⟩, ⟨areaIndex (2,3,4),true,(82903/250000)⟩, ⟨areaIndex (1,5,9),true,(21311/40000)⟩,
   ⟨areaIndex (1,4,5),true,(322101/1000000)⟩, ⟨areaIndex (0,1,9),true,(166787/500000)⟩, ⟨areaIndex (0,1,4),true,(333127/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(87483/125000)⟩, ⟨areaIndex (0,1,8),true,(147127/1000000)⟩, ⟨areaIndex (2,5,8),true,(30591/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 2,[9, 71, 73, 3, 24],⟨areaIndex (2,5,7),true,(136131/1000000)⟩⟩, .regular ⟨.polynomial 34,[85, 69, 82, 5, 26],⟨areaIndex (1,3,4),true,(252353/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[97, 3, 93, 7, 56],⟨areaIndex (0,5,9),true,(22559/125000)⟩⟩, .regular ⟨.polynomial 5,[12, 63, 5, 68, 30],⟨areaIndex (2,5,8),true,(123289/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 75, 96, 87, 12, 77, 33],⟨areaIndex (0,2,7),true,(110087/1000000)⟩⟩, .regular ⟨.polynomial 9,[89, 67, 14, 83, 31, 72, 59],⟨areaIndex (2,4,8),true,(59119/500000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 84, 11, 73, 85, 68, 60],⟨areaIndex (4,8,9),true,(106537/1000000)⟩⟩, .regular ⟨.polynomial 38,[15, 67, 85, 4, 95, 12, 35],⟨areaIndex (0,1,8),true,(147419/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 93, 100, 84, 16, 71, 38],⟨areaIndex (4,7,9),true,(111507/1000000)⟩⟩, .regular ⟨.polynomial 10,[90, 94, 100, 85, 104, 72, 39],⟨areaIndex (5,7,9),true,(3173/25000)⟩⟩,
   .regular ⟨.polynomial 40,[2, 98, 88],⟨areaIndex (0,1,4),true,(333419/1000000)⟩⟩, .regular ⟨.polynomial 15,[5, 7, 73],⟨areaIndex (2,4,5),true,(334527/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(334527/1000000)⟩, ⟨areaIndex (0,1,4),true,(333419/1000000)⟩, ⟨areaIndex (5,7,9),true,(3173/25000)⟩,
   ⟨areaIndex (4,7,9),true,(111507/1000000)⟩, ⟨areaIndex (0,1,8),true,(147419/1000000)⟩, ⟨areaIndex (4,8,9),true,(106537/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(59119/500000)⟩, ⟨areaIndex (0,2,7),true,(110087/1000000)⟩, ⟨areaIndex (2,5,8),true,(123289/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(22559/125000)⟩, ⟨areaIndex (1,3,4),true,(252353/1000000)⟩, ⟨areaIndex (2,5,7),true,(136131/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[83, 81, 3],⟨areaIndex (2,4,9),true,(297507/1000000)⟩⟩, .regular ⟨.polynomial 16,[12, 82, 3],⟨areaIndex (2,5,9),true,(356051/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (1,3,4),false,(666581/1000000)⟩⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (4,5,9),false,(643949/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[20],⟨areaIndex (2,4,5),false,(167097/250000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (2,3,4),false,(665473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[76, 94, 103, 31, 104, 30, 78],⟨areaIndex (5,7,8),true,(3947/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[75, 88, 104, 14, 111, 23, 85],⟨areaIndex (3,4,7),true,(76121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[76, 89, 105, 15, 110, 40, 37],⟨areaIndex (3,7,8),true,(132707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[76, 86, 107, 111, 106, 84, 11],⟨areaIndex (7,8,9),true,(48439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[75, 84, 34, 100, 106, 26, 31],⟨areaIndex (2,3,8),true,(21001/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[76, 85, 35, 101, 106, 94, 22],⟨areaIndex (2,7,8),true,(97939/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(97939/1000000)⟩, ⟨areaIndex (2,3,8),true,(21001/62500)⟩, ⟨areaIndex (7,8,9),true,(48439/500000)⟩,
   ⟨areaIndex (3,7,8),true,(132707/1000000)⟩, ⟨areaIndex (3,4,7),true,(76121/500000)⟩, ⟨areaIndex (5,7,8),true,(3947/40000)⟩,
   ⟨areaIndex (2,3,4),false,(665473/1000000)⟩, ⟨areaIndex (2,4,5),false,(167097/250000)⟩, ⟨areaIndex (4,5,9),false,(643949/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(666581/1000000)⟩, ⟨areaIndex (2,5,9),true,(356051/1000000)⟩, ⟨areaIndex (2,4,9),true,(297507/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[77, 86, 36, 102, 103, 90, 25],⟨areaIndex (3,8,9),true,(140481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 5, 96, 98, 51, 106, 31],⟨areaIndex (1,5,7),true,(82889/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 6, 97, 99, 35, 14],⟨areaIndex (2,5,7),true,(36139/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 7, 98, 100, 52, 95],⟨areaIndex (3,5,7),false,(640497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[77, 19, 97, 99, 126, 17, 35],⟨areaIndex (0,1,7),true,(6453/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 10, 8, 94, 110, 3],⟨areaIndex (1,5,8),true,(71211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 11, 9, 95, 39, 3],⟨areaIndex (2,5,8),true,(12881/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[15, 91, 24, 93, 20, 126, 38],⟨areaIndex (0,1,8),true,(32493/200000)⟩⟩,
   .regular ⟨.polynomial 24,[8, 13],⟨areaIndex (2,3,5),true,(87933/125000)⟩⟩, .regular ⟨.polynomial 25,[1, 121, 111],⟨areaIndex (0,1,4),true,(69693/200000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 119, 110],⟨areaIndex (0,1,9),true,(13893/40000)⟩⟩, .regular ⟨.polynomial 27,[113, 5, 97],⟨areaIndex (1,4,5),true,(164211/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(164211/500000)⟩, ⟨areaIndex (0,1,9),true,(13893/40000)⟩, ⟨areaIndex (0,1,4),true,(69693/200000)⟩,
   ⟨areaIndex (2,3,5),true,(87933/125000)⟩, ⟨areaIndex (0,1,8),true,(32493/200000)⟩, ⟨areaIndex (2,5,8),true,(12881/100000)⟩,
   ⟨areaIndex (1,5,8),true,(71211/500000)⟩, ⟨areaIndex (0,1,7),true,(6453/40000)⟩, ⟨areaIndex (3,5,7),false,(640497/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(36139/250000)⟩, ⟨areaIndex (1,5,7),true,(82889/250000)⟩, ⟨areaIndex (3,8,9),true,(140481/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[10, 112, 26],⟨areaIndex (1,5,9),true,(137869/250000)⟩⟩, .regular ⟨.polynomial 29,[110, 108, 17],⟨areaIndex (2,3,4),true,(169121/500000)⟩⟩,
   .regular ⟨.polynomial 30,[32, 7, 100],⟨areaIndex (2,4,5),true,(21253/62500)⟩⟩, .regular ⟨.polynomial 32,[104, 14, 99],⟨areaIndex (3,5,9),true,(326481/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[135, 119, 5, 121, 91],⟨areaIndex (0,1,3),true,(62543/250000)⟩⟩, .regular ⟨.polynomial 2,[8, 112, 114, 2, 23],⟨areaIndex (2,5,7),true,(145831/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[126, 110, 123, 4, 67],⟨areaIndex (1,3,4),true,(256827/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 24, 1, 108, 15],⟨areaIndex (2,5,8),true,(2591/20000)⟩⟩,
   .regular ⟨.polynomial 43,[109, 31, 104, 6, 4, 38, 27],⟨areaIndex (3,8,9),true,(146213/1000000)⟩⟩, .regular ⟨.polynomial 36,[4, 116, 137, 128, 11, 118, 30],⟨areaIndex (0,2,7),true,(61223/500000)⟩⟩,
   .regular ⟨.polynomial 9,[130, 108, 13, 124, 72, 113, 100],⟨areaIndex (2,4,8),true,(118577/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 125, 10, 114, 126, 109, 101],⟨areaIndex (4,8,9),true,(108753/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(108753/1000000)⟩, ⟨areaIndex (2,4,8),true,(118577/1000000)⟩, ⟨areaIndex (0,2,7),true,(61223/500000)⟩,
   ⟨areaIndex (3,8,9),true,(146213/1000000)⟩, ⟨areaIndex (2,5,8),true,(2591/20000)⟩, ⟨areaIndex (1,3,4),true,(256827/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(145831/1000000)⟩, ⟨areaIndex (0,1,3),true,(62543/250000)⟩, ⟨areaIndex (3,5,9),true,(326481/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(21253/62500)⟩, ⟨areaIndex (2,3,4),true,(169121/500000)⟩, ⟨areaIndex (1,5,9),true,(137869/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 39,[5, 133, 140, 124, 14, 111, 78],⟨areaIndex (4,7,9),true,(57031/500000)⟩⟩, .regular ⟨.polynomial 15,[2, 5, 111],⟨areaIndex (2,4,5),true,(341127/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[121, 119, 1],⟨areaIndex (2,4,9),true,(150031/500000)⟩⟩, .regular ⟨.polynomial 16,[9, 120, 41],⟨areaIndex (2,5,9),true,(365751/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[117, 7, 112],⟨areaIndex (3,5,9),true,(332213/1000000)⟩⟩, .regular ⟨.polynomial 18,[19],⟨areaIndex (1,3,4),false,(130307/200000)⟩⟩,
   .regular ⟨.polynomial 19,[2],⟨areaIndex (4,5,9),false,(634249/1000000)⟩⟩, .regular ⟨.polynomial 23,[17],⟨areaIndex (2,4,5),false,(330879/500000)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (2,3,4),false,(658873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[115, 133, 142, 28, 143, 27, 117],⟨areaIndex (5,7,8),true,(99507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[114, 127, 143, 12, 150, 20, 124],⟨areaIndex (3,4,7),true,(153167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[115, 128, 144, 13, 149, 36, 14],⟨areaIndex (3,7,8),true,(136681/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(136681/1000000)⟩, ⟨areaIndex (3,4,7),true,(153167/1000000)⟩, ⟨areaIndex (5,7,8),true,(99507/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(658873/1000000)⟩, ⟨areaIndex (2,4,5),false,(330879/500000)⟩, ⟨areaIndex (4,5,9),false,(634249/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(130307/200000)⟩, ⟨areaIndex (3,5,9),true,(332213/1000000)⟩, ⟨areaIndex (2,5,9),true,(365751/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(150031/500000)⟩, ⟨areaIndex (2,4,5),true,(341127/1000000)⟩, ⟨areaIndex (4,7,9),true,(57031/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[113, 122, 30, 138, 144, 22, 27],⟨areaIndex (2,3,8),true,(169/500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[114, 123, 31, 139, 144, 132, 19],⟨areaIndex (2,7,8),true,(1981/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 3, 133, 135, 88, 143, 26],⟨areaIndex (1,5,7),true,(13319/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 134, 136, 30, 13],⟨areaIndex (2,5,7),true,(36861/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 135, 137, 89, 132],⟨areaIndex (3,5,7),false,(637827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[114, 16, 134, 136, 163, 31, 30],⟨areaIndex (0,1,7),true,(20677/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 8, 6, 131, 147, 3],⟨areaIndex (1,5,8),true,(144023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 9, 7, 132, 34, 3],⟨areaIndex (2,5,8),true,(26249/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[13, 128, 20, 130, 34, 163, 33],⟨areaIndex (0,1,8),true,(671/4000)⟩⟩, .regular ⟨.polynomial 24,[7, 11],⟨areaIndex (2,3,5),true,(705407/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[1, 158, 148],⟨areaIndex (0,1,4),true,(283/800)⟩⟩, .regular ⟨.polynomial 26,[5, 156, 147],⟨areaIndex (0,1,9),true,(43927/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(43927/125000)⟩, ⟨areaIndex (0,1,4),true,(283/800)⟩, ⟨areaIndex (2,3,5),true,(705407/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(671/4000)⟩, ⟨areaIndex (2,5,8),true,(26249/200000)⟩, ⟨areaIndex (1,5,8),true,(144023/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(20677/125000)⟩, ⟨areaIndex (3,5,7),false,(637827/1000000)⟩, ⟨areaIndex (2,5,7),true,(36861/250000)⟩,
   ⟨areaIndex (1,5,7),true,(13319/40000)⟩, ⟨areaIndex (2,7,8),true,(1981/20000)⟩, ⟨areaIndex (2,3,8),true,(169/500)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 27,[150, 5, 134],⟨areaIndex (1,4,5),true,(330023/1000000)⟩⟩, .regular ⟨.polynomial 28,[10, 149, 63],⟨areaIndex (1,5,9),true,(110579/200000)⟩⟩,
   .regular ⟨.polynomial 29,[147, 145, 15],⟨areaIndex (2,3,4),true,(339167/1000000)⟩⟩, .regular ⟨.polynomial 30,[28, 7, 137],⟨areaIndex (2,4,5),true,(171411/500000)⟩⟩,
   .regular ⟨.polynomial 33,[171, 155, 4, 157, 127],⟨areaIndex (0,1,3),true,(126399/500000)⟩⟩, .regular ⟨.polynomial 2,[7, 148, 150, 1, 20],⟨areaIndex (2,5,7),true,(147957/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[162, 146, 159, 3, 103],⟨areaIndex (1,3,4),true,(257451/1000000)⟩⟩, .regular ⟨.polynomial 42,[9, 21, 1, 144, 14],⟨areaIndex (2,5,8),true,(131623/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[145, 29, 140, 5, 27, 33, 24],⟨areaIndex (3,8,9),true,(149361/1000000)⟩⟩, .regular ⟨.polynomial 36,[4, 152, 173, 164, 10, 154, 27],⟨areaIndex (0,2,7),true,(63201/500000)⟩⟩,
   .regular ⟨.polynomial 9,[166, 144, 12, 160, 108, 149, 136],⟨areaIndex (2,4,8),true,(118759/1000000)⟩⟩, .regular ⟨.polynomial 37,[30, 161, 9, 150, 162, 145, 137],⟨areaIndex (4,8,9),true,(4377/40000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(4377/40000)⟩, ⟨areaIndex (2,4,8),true,(118759/1000000)⟩, ⟨areaIndex (0,2,7),true,(63201/500000)⟩,
   ⟨areaIndex (3,8,9),true,(149361/1000000)⟩, ⟨areaIndex (2,5,8),true,(131623/1000000)⟩, ⟨areaIndex (1,3,4),true,(257451/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(147957/1000000)⟩, ⟨areaIndex (0,1,3),true,(126399/500000)⟩, ⟨areaIndex (2,4,5),true,(171411/500000)⟩,
   ⟨areaIndex (2,3,4),true,(339167/1000000)⟩, ⟨areaIndex (1,5,9),true,(110579/200000)⟩, ⟨areaIndex (1,4,5),true,(330023/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 39,[5, 169, 176, 160, 13, 147, 114],⟨areaIndex (4,7,9),true,(14353/125000)⟩⟩, .regular ⟨.polynomial 15,[2, 5, 147],⟨areaIndex (2,4,5),true,(171691/500000)⟩⟩,
   .regular ⟨.polynomial 41,[157, 155, 1],⟨areaIndex (2,4,9),true,(37603/125000)⟩⟩, .regular ⟨.polynomial 16,[9, 156, 77],⟨areaIndex (2,5,9),true,(367877/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[153, 7, 148],⟨areaIndex (3,5,9),true,(335361/1000000)⟩⟩, .regular ⟨.polynomial 18,[18],⟨areaIndex (1,3,4),false,(517/800)⟩⟩,
   .regular ⟨.polynomial 19,[2],⟨areaIndex (4,5,9),false,(632123/1000000)⟩⟩, .regular ⟨.polynomial 23,[16],⟨areaIndex (2,4,5),false,(660833/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (2,3,4),false,(328309/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[151, 169, 178, 27, 179, 26, 153],⟨areaIndex (5,7,8),true,(49859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[150, 163, 179, 12, 186, 19, 160],⟨areaIndex (3,4,7),true,(9581/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[151, 164, 180, 13, 185, 34, 14],⟨areaIndex (3,7,8),true,(13787/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(13787/100000)⟩, ⟨areaIndex (3,4,7),true,(9581/62500)⟩, ⟨areaIndex (5,7,8),true,(49859/500000)⟩,
   ⟨areaIndex (2,3,4),false,(328309/500000)⟩, ⟨areaIndex (2,4,5),false,(660833/1000000)⟩, ⟨areaIndex (4,5,9),false,(632123/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(517/800)⟩, ⟨areaIndex (3,5,9),true,(335361/1000000)⟩, ⟨areaIndex (2,5,9),true,(367877/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(37603/125000)⟩, ⟨areaIndex (2,4,5),true,(171691/500000)⟩, ⟨areaIndex (4,7,9),true,(14353/125000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[149, 158, 29, 174, 180, 21, 26],⟨areaIndex (2,3,8),true,(42313/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[150, 159, 30, 175, 180, 168, 19],⟨areaIndex (2,7,8),true,(99293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 3, 169, 171, 124, 179, 25],⟨areaIndex (1,5,7),true,(333387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 170, 172, 29, 13],⟨areaIndex (2,5,7),true,(29709/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 171, 173, 125, 168],⟨areaIndex (3,5,7),false,(636903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[150, 16, 170, 172, 199, 30, 29],⟨areaIndex (0,1,7),true,(41687/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 8, 6, 167, 183, 3],⟨areaIndex (1,5,8),true,(28899/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 9, 7, 168, 33, 3],⟨areaIndex (2,5,8),true,(132133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[13, 164, 20, 166, 33, 199, 32],⟨areaIndex (0,1,8),true,(169381/1000000)⟩⟩, .regular ⟨.polynomial 24,[7, 11],⟨areaIndex (2,3,5),true,(705861/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[1, 194, 184],⟨areaIndex (0,1,4),true,(355381/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 192, 183],⟨areaIndex (0,1,9),true,(88187/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(88187/250000)⟩, ⟨areaIndex (0,1,4),true,(355381/1000000)⟩, ⟨areaIndex (2,3,5),true,(705861/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(169381/1000000)⟩, ⟨areaIndex (2,5,8),true,(132133/1000000)⟩, ⟨areaIndex (1,5,8),true,(28899/200000)⟩,
   ⟨areaIndex (0,1,7),true,(41687/250000)⟩, ⟨areaIndex (3,5,7),false,(636903/1000000)⟩, ⟨areaIndex (2,5,7),true,(29709/200000)⟩,
   ⟨areaIndex (1,5,7),true,(333387/1000000)⟩, ⟨areaIndex (2,7,8),true,(99293/1000000)⟩, ⟨areaIndex (2,3,8),true,(42313/125000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 27,[186, 5, 170],⟨areaIndex (1,4,5),true,(66099/200000)⟩⟩, .regular ⟨.polynomial 28,[10, 185, 99],⟨areaIndex (1,5,9),true,(553307/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[183, 181, 15],⟨areaIndex (2,3,4),true,(10603/31250)⟩⟩, .regular ⟨.polynomial 30,[28, 7, 173],⟨areaIndex (2,4,5),true,(85973/250000)⟩⟩,
   .regular ⟨.polynomial 33,[207, 191, 4, 193, 163],⟨areaIndex (0,1,3),true,(253653/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 184, 186, 1, 20],⟨areaIndex (2,5,7),true,(148681/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[198, 182, 195, 3, 139],⟨areaIndex (1,3,4),true,(128769/500000)⟩⟩, .regular ⟨.polynomial 42,[9, 21, 1, 180, 14],⟨areaIndex (2,5,8),true,(2066/15625)⟩⟩,
   .regular ⟨.polynomial 43,[181, 29, 176, 5, 27, 33, 24],⟨areaIndex (3,8,9),true,(150353/1000000)⟩⟩, .regular ⟨.polynomial 36,[4, 188, 209, 200, 10, 190, 27],⟨areaIndex (0,2,7),true,(63897/500000)⟩⟩,
   .regular ⟨.polynomial 45,[186, 201, 9, 191, 199, 189, 28],⟨areaIndex (2,5,7),true,(149011/1000000)⟩⟩, .regular ⟨.polynomial 9,[203, 181, 13, 197, 145, 186, 173],⟨areaIndex (2,4,8),true,(59401/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(59401/500000)⟩, ⟨areaIndex (2,5,7),true,(149011/1000000)⟩, ⟨areaIndex (0,2,7),true,(63897/500000)⟩,
   ⟨areaIndex (3,8,9),true,(150353/1000000)⟩, ⟨areaIndex (2,5,8),true,(2066/15625)⟩, ⟨areaIndex (1,3,4),true,(128769/500000)⟩,
   ⟨areaIndex (2,5,7),true,(148681/1000000)⟩, ⟨areaIndex (0,1,3),true,(253653/1000000)⟩, ⟨areaIndex (2,4,5),true,(85973/250000)⟩,
   ⟨areaIndex (2,3,4),true,(10603/31250)⟩, ⟨areaIndex (1,5,9),true,(553307/1000000)⟩, ⟨areaIndex (1,4,5),true,(66099/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 37,[31, 198, 10, 187, 199, 182, 174],⟨areaIndex (4,8,9),true,(343/3125)⟩⟩, .regular ⟨.polynomial 39,[6, 206, 213, 197, 14, 184, 151],⟨areaIndex (4,7,9),true,(57523/500000)⟩⟩,
   .regular ⟨.polynomial 15,[2, 6, 184],⟨areaIndex (2,4,5),true,(172013/500000)⟩⟩, .regular ⟨.polynomial 41,[194, 192, 1],⟨areaIndex (2,4,9),true,(150523/500000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 193, 114],⟨areaIndex (2,5,9),true,(368931/1000000)⟩⟩, .regular ⟨.polynomial 44,[190, 8, 185],⟨areaIndex (3,5,9),true,(336353/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[19],⟨areaIndex (1,3,4),false,(644619/1000000)⟩⟩, .regular ⟨.polynomial 19,[2],⟨areaIndex (4,5,9),false,(631069/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[17],⟨areaIndex (2,4,5),false,(20647/31250)⟩⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (2,3,4),false,(327987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[188, 206, 215, 28, 216, 27, 190],⟨areaIndex (5,7,8),true,(4989/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[187, 200, 216, 13, 223, 20, 197],⟨areaIndex (3,4,7),true,(76657/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(76657/500000)⟩, ⟨areaIndex (5,7,8),true,(4989/50000)⟩, ⟨areaIndex (2,3,4),false,(327987/500000)⟩,
   ⟨areaIndex (2,4,5),false,(20647/31250)⟩, ⟨areaIndex (4,5,9),false,(631069/1000000)⟩, ⟨areaIndex (1,3,4),false,(644619/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(336353/1000000)⟩, ⟨areaIndex (2,5,9),true,(368931/1000000)⟩, ⟨areaIndex (2,4,9),true,(150523/500000)⟩,
   ⟨areaIndex (2,4,5),true,(172013/500000)⟩, ⟨areaIndex (4,7,9),true,(57523/500000)⟩, ⟨areaIndex (4,8,9),true,(343/3125)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[188, 201, 217, 14, 222, 35, 15],⟨areaIndex (3,7,8),true,(138249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[186, 195, 30, 211, 217, 22, 27],⟨areaIndex (2,3,8),true,(338613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[187, 196, 31, 212, 217, 205, 15],⟨areaIndex (2,7,8),true,(49707/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 3, 206, 208, 161, 216, 26],⟨areaIndex (1,5,7),true,(333507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 4, 207, 209, 161, 204],⟨areaIndex (3,5,7),false,(318319/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[186, 15, 206, 208, 235, 30, 29],⟨areaIndex (0,1,7),true,(2612/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 7, 5, 203, 219, 2],⟨areaIndex (1,5,8),true,(144633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[11, 199, 18, 201, 32, 234, 31],⟨areaIndex (0,1,8),true,(33989/200000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 9],⟨areaIndex (2,3,5),true,(176511/250000)⟩⟩, .regular ⟨.polynomial 25,[1, 229, 219],⟨areaIndex (0,1,4),true,(71189/200000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 227, 218],⟨areaIndex (0,1,9),true,(22073/62500)⟩⟩, .regular ⟨.polynomial 27,[221, 4, 205],⟨areaIndex (1,4,5),true,(330633/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(330633/1000000)⟩, ⟨areaIndex (0,1,9),true,(22073/62500)⟩, ⟨areaIndex (0,1,4),true,(71189/200000)⟩,
   ⟨areaIndex (2,3,5),true,(176511/250000)⟩, ⟨areaIndex (0,1,8),true,(33989/200000)⟩, ⟨areaIndex (1,5,8),true,(144633/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(2612/15625)⟩, ⟨areaIndex (3,5,7),false,(318319/500000)⟩, ⟨areaIndex (1,5,7),true,(333507/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(49707/500000)⟩, ⟨areaIndex (2,3,8),true,(338613/1000000)⟩, ⟨areaIndex (3,7,8),true,(138249/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 28,[8, 220, 134],⟨areaIndex (1,5,9),true,(553427/1000000)⟩⟩, .regular ⟨.polynomial 29,[218, 216, 13],⟨areaIndex (2,3,4),true,(169657/500000)⟩⟩,
   .regular ⟨.polynomial 33,[241, 225, 3, 227, 197],⟨areaIndex (0,1,3),true,(253923/1000000)⟩⟩, .regular ⟨.polynomial 34,[231, 215, 228, 1, 172],⟨areaIndex (1,3,4),true,(5151/20000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 17, 29, 213, 11],⟨areaIndex (2,5,8),true,(5297/40000)⟩⟩, .regular ⟨.polynomial 43,[214, 25, 209, 3, 23, 29, 20],⟨areaIndex (3,8,9),true,(18827/125000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 221, 242, 233, 8, 223, 23],⟨areaIndex (0,2,7),true,(64119/500000)⟩⟩, .regular ⟨.polynomial 45,[219, 234, 7, 224, 232, 222, 24],⟨areaIndex (2,5,7),true,(4669/31250)⟩⟩,
   .regular ⟨.polynomial 9,[236, 214, 11, 230, 178, 219, 206],⟨areaIndex (2,4,8),true,(118819/1000000)⟩⟩, .regular ⟨.polynomial 37,[27, 231, 8, 220, 232, 215, 207],⟨areaIndex (4,8,9),true,(13733/125000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 239, 246, 230, 12, 217, 184],⟨areaIndex (4,7,9),true,(1439/12500)⟩⟩, .regular ⟨.polynomial 15,[2, 6, 217],⟨areaIndex (2,4,5),true,(86061/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(86061/250000)⟩, ⟨areaIndex (4,7,9),true,(1439/12500)⟩, ⟨areaIndex (4,8,9),true,(13733/125000)⟩,
   ⟨areaIndex (2,4,8),true,(118819/1000000)⟩, ⟨areaIndex (2,5,7),true,(4669/31250)⟩, ⟨areaIndex (0,2,7),true,(64119/500000)⟩,
   ⟨areaIndex (3,8,9),true,(18827/125000)⟩, ⟨areaIndex (2,5,8),true,(5297/40000)⟩, ⟨areaIndex (1,3,4),true,(5151/20000)⟩,
   ⟨areaIndex (0,1,3),true,(253923/1000000)⟩, ⟨areaIndex (2,3,4),true,(169657/500000)⟩, ⟨areaIndex (1,5,9),true,(553427/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 41,[227, 225, 1],⟨areaIndex (2,4,9),true,(941/3125)⟩⟩, .regular ⟨.polynomial 16,[5, 226, 147],⟨areaIndex (2,5,9),true,(23083/62500)⟩⟩,
   .regular ⟨.polynomial 44,[223, 8, 218],⟨areaIndex (3,5,9),true,(42077/125000)⟩⟩, .regular ⟨.polynomial 18,[17],⟨areaIndex (1,3,4),false,(128811/200000)⟩⟩,
   .regular ⟨.polynomial 19,[2],⟨areaIndex (4,5,9),false,(39417/62500)⟩⟩, .regular ⟨.polynomial 23,[15],⟨areaIndex (2,4,5),false,(330343/500000)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (2,3,4),false,(163939/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[221, 239, 248, 25, 249, 24, 223],⟨areaIndex (5,7,8),true,(99799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[220, 233, 249, 13, 256, 18, 230],⟨areaIndex (3,4,7),true,(153317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[221, 234, 250, 14, 255, 31, 15],⟨areaIndex (3,7,8),true,(138353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[219, 228, 27, 244, 250, 20, 25],⟨areaIndex (2,3,8),true,(42331/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[220, 229, 28, 245, 250, 238, 15],⟨areaIndex (2,7,8),true,(99459/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(99459/1000000)⟩, ⟨areaIndex (2,3,8),true,(42331/125000)⟩, ⟨areaIndex (3,7,8),true,(138353/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(153317/1000000)⟩, ⟨areaIndex (5,7,8),true,(99799/1000000)⟩, ⟨areaIndex (2,3,4),false,(163939/250000)⟩,
   ⟨areaIndex (2,4,5),false,(330343/500000)⟩, ⟨areaIndex (4,5,9),false,(39417/62500)⟩, ⟨areaIndex (1,3,4),false,(128811/200000)⟩,
   ⟨areaIndex (3,5,9),true,(42077/125000)⟩, ⟨areaIndex (2,5,9),true,(23083/62500)⟩, ⟨areaIndex (2,4,9),true,(941/3125)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 3, 239, 241, 194, 249, 24],⟨areaIndex (1,5,7),true,(66709/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 4, 240, 242, 194, 237],⟨areaIndex (3,5,7),false,(159137/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[219, 15, 239, 241, 268, 28, 27],⟨areaIndex (0,1,7),true,(41827/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 7, 5, 236, 252, 2],⟨areaIndex (1,5,8),true,(144677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[11, 232, 18, 234, 30, 267, 29],⟨areaIndex (0,1,8),true,(170139/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 9],⟨areaIndex (2,3,5),true,(176527/250000)⟩⟩,
   .regular ⟨.polynomial 25,[1, 262, 252],⟨areaIndex (0,1,4),true,(356139/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 260, 251],⟨areaIndex (0,1,9),true,(88327/250000)⟩⟩,
   .regular ⟨.polynomial 27,[254, 4, 238],⟨areaIndex (1,4,5),true,(330677/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 253, 167],⟨areaIndex (1,5,9),true,(110693/200000)⟩⟩,
   .regular ⟨.polynomial 29,[251, 249, 13],⟨areaIndex (2,3,4),true,(339317/1000000)⟩⟩, .regular ⟨.polynomial 33,[274, 258, 3, 260, 230],⟨areaIndex (0,1,3),true,(254013/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(254013/1000000)⟩, ⟨areaIndex (2,3,4),true,(339317/1000000)⟩, ⟨areaIndex (1,5,9),true,(110693/200000)⟩,
   ⟨areaIndex (1,4,5),true,(330677/1000000)⟩, ⟨areaIndex (0,1,9),true,(88327/250000)⟩, ⟨areaIndex (0,1,4),true,(356139/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(176527/250000)⟩, ⟨areaIndex (0,1,8),true,(170139/1000000)⟩, ⟨areaIndex (1,5,8),true,(144677/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(41827/250000)⟩, ⟨areaIndex (3,5,7),false,(159137/250000)⟩, ⟨areaIndex (1,5,7),true,(66709/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 34,[264, 248, 261, 1, 205],⟨areaIndex (1,3,4),true,(16097/62500)⟩⟩, .regular ⟨.polynomial 42,[7, 17, 29, 246, 11],⟨areaIndex (2,5,8),true,(132533/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[247, 25, 242, 3, 23, 29, 20],⟨areaIndex (3,8,9),true,(150687/1000000)⟩⟩, .regular ⟨.polynomial 36,[3, 254, 275, 266, 8, 256, 23],⟨areaIndex (0,2,7),true,(128391/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[252, 267, 7, 257, 265, 255, 24],⟨areaIndex (2,5,7),true,(29909/200000)⟩⟩, .regular ⟨.polynomial 9,[269, 247, 11, 263, 211, 252, 239],⟨areaIndex (2,4,8),true,(4753/40000)⟩⟩,
   .regular ⟨.polynomial 37,[27, 264, 8, 253, 265, 248, 240],⟨areaIndex (4,8,9),true,(109893/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 272, 279, 263, 12, 250, 217],⟨areaIndex (4,7,9),true,(23029/200000)⟩⟩,
   .regular ⟨.polynomial 15,[2, 6, 250],⟨areaIndex (2,4,5),true,(172179/500000)⟩⟩, .regular ⟨.polynomial 41,[260, 258, 1],⟨areaIndex (2,4,9),true,(60229/200000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 259, 180],⟨areaIndex (2,5,9),true,(73893/200000)⟩⟩, .regular ⟨.polynomial 44,[256, 8, 251],⟨areaIndex (3,5,9),true,(336687/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(336687/1000000)⟩, ⟨areaIndex (2,5,9),true,(73893/200000)⟩, ⟨areaIndex (2,4,9),true,(60229/200000)⟩,
   ⟨areaIndex (2,4,5),true,(172179/500000)⟩, ⟨areaIndex (4,7,9),true,(23029/200000)⟩, ⟨areaIndex (4,8,9),true,(109893/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(4753/40000)⟩, ⟨areaIndex (2,5,7),true,(29909/200000)⟩, ⟨areaIndex (0,2,7),true,(128391/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(150687/1000000)⟩, ⟨areaIndex (2,5,8),true,(132533/1000000)⟩, ⟨areaIndex (1,3,4),true,(16097/62500)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 18,[17],⟨areaIndex (1,3,4),false,(643861/1000000)⟩⟩, .regular ⟨.polynomial 19,[2],⟨areaIndex (4,5,9),false,(126107/200000)⟩⟩,
   .regular ⟨.polynomial 23,[15],⟨areaIndex (2,4,5),false,(660683/1000000)⟩⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (2,3,4),false,(327821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[254, 272, 281, 25, 282, 24, 256],⟨areaIndex (5,7,8),true,(24951/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[253, 266, 282, 13, 287, 30, 14],⟨areaIndex (3,7,8),true,(8649/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[251, 260, 26, 276, 282, 19, 24],⟨areaIndex (2,3,8),true,(338659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[252, 261, 27, 277, 282, 270, 14],⟨areaIndex (2,7,8),true,(3979/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[4, 35, 271, 273, 226, 281, 23],⟨areaIndex (1,5,7),true,(333561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 36, 272, 274, 226, 269],⟨areaIndex (3,5,7),false,(636501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[251, 14, 271, 273, 300, 27, 26],⟨areaIndex (0,1,7),true,(41839/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 6, 5, 268, 284, 2],⟨areaIndex (1,5,8),true,(28939/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(28939/200000)⟩, ⟨areaIndex (0,1,7),true,(41839/250000)⟩, ⟨areaIndex (3,5,7),false,(636501/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(333561/1000000)⟩, ⟨areaIndex (2,7,8),true,(3979/40000)⟩, ⟨areaIndex (2,3,8),true,(338659/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(8649/62500)⟩, ⟨areaIndex (5,7,8),true,(24951/250000)⟩, ⟨areaIndex (2,3,4),false,(327821/500000)⟩,
   ⟨areaIndex (2,4,5),false,(660683/1000000)⟩, ⟨areaIndex (4,5,9),false,(126107/200000)⟩, ⟨areaIndex (1,3,4),false,(643861/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[10, 264, 17, 266, 29, 299, 28],⟨areaIndex (0,1,8),true,(34041/200000)⟩⟩, .regular ⟨.polynomial 24,[5, 8],⟨areaIndex (2,3,5),true,(706129/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[1, 294, 284],⟨areaIndex (0,1,4),true,(71241/200000)⟩⟩, .regular ⟨.polynomial 26,[4, 292, 283],⟨areaIndex (0,1,9),true,(88339/250000)⟩⟩,
   .regular ⟨.polynomial 27,[286, 4, 270],⟨areaIndex (1,4,5),true,(66139/200000)⟩⟩, .regular ⟨.polynomial 28,[8, 285, 199],⟨areaIndex (1,5,9),true,(553481/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[305, 289, 2, 291, 261],⟨areaIndex (0,1,3),true,(63511/250000)⟩⟩, .regular ⟨.polynomial 42,[5, 14, 26, 276, 9],⟨areaIndex (2,5,8),true,(132571/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[277, 22, 272, 33, 20, 26, 17],⟨areaIndex (3,8,9),true,(150707/1000000)⟩⟩, .regular ⟨.polynomial 36,[2, 284, 305, 296, 6, 286, 20],⟨areaIndex (0,2,7),true,(32111/250000)⟩⟩,
   .regular ⟨.polynomial 45,[282, 297, 5, 287, 295, 285, 21],⟨areaIndex (2,5,7),true,(149593/1000000)⟩⟩, .regular ⟨.polynomial 9,[299, 277, 9, 293, 241, 282, 269],⟨areaIndex (2,4,8),true,(118827/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(118827/1000000)⟩, ⟨areaIndex (2,5,7),true,(149593/1000000)⟩, ⟨areaIndex (0,2,7),true,(32111/250000)⟩,
   ⟨areaIndex (3,8,9),true,(150707/1000000)⟩, ⟨areaIndex (2,5,8),true,(132571/1000000)⟩, ⟨areaIndex (0,1,3),true,(63511/250000)⟩,
   ⟨areaIndex (1,5,9),true,(553481/1000000)⟩, ⟨areaIndex (1,4,5),true,(66139/200000)⟩, ⟨areaIndex (0,1,9),true,(88339/250000)⟩,
   ⟨areaIndex (0,1,4),true,(71241/200000)⟩, ⟨areaIndex (2,3,5),true,(706129/1000000)⟩, ⟨areaIndex (0,1,8),true,(34041/200000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 37,[24, 294, 6, 283, 295, 278, 270],⟨areaIndex (4,8,9),true,(109901/1000000)⟩⟩, .regular ⟨.polynomial 39,[36, 302, 309, 293, 10, 280, 247],⟨areaIndex (4,7,9),true,(57577/500000)⟩⟩,
   .regular ⟨.polynomial 15,[2, 6, 280],⟨areaIndex (2,4,5),true,(172199/500000)⟩⟩, .regular ⟨.polynomial 16,[4, 288, 209],⟨areaIndex (2,5,9),true,(369513/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[285, 7, 280],⟨areaIndex (3,5,9),true,(336707/1000000)⟩⟩, .regular ⟨.polynomial 18,[14],⟨areaIndex (1,3,4),false,(128759/200000)⟩⟩,
   .regular ⟨.polynomial 19,[2],⟨areaIndex (4,5,9),false,(630487/1000000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (2,3,4),false,(327801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[282, 300, 309, 21, 310, 20, 284],⟨areaIndex (5,7,8),true,(99807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[281, 294, 310, 11, 315, 26, 12],⟨areaIndex (3,7,8),true,(69197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[2, 61, 297, 299, 252, 307, 17],⟨areaIndex (1,5,7),true,(166783/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[3, 62, 298, 300, 252, 295],⟨areaIndex (3,5,7),false,(159121/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(159121/250000)⟩, ⟨areaIndex (1,5,7),true,(166783/500000)⟩, ⟨areaIndex (3,7,8),true,(69197/500000)⟩,
   ⟨areaIndex (5,7,8),true,(99807/1000000)⟩, ⟨areaIndex (2,3,4),false,(327801/500000)⟩, ⟨areaIndex (4,5,9),false,(630487/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(128759/200000)⟩, ⟨areaIndex (3,5,9),true,(336707/1000000)⟩, ⟨areaIndex (2,5,9),true,(369513/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(172199/500000)⟩, ⟨areaIndex (4,7,9),true,(57577/500000)⟩, ⟨areaIndex (4,8,9),true,(109901/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[277, 10, 297, 299, 326, 21, 20],⟨areaIndex (0,1,7),true,(41843/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 4, 3, 294, 310, 2],⟨areaIndex (1,5,8),true,(72351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[7, 290, 13, 292, 23, 325, 22],⟨areaIndex (0,1,8),true,(170227/1000000)⟩⟩, .regular ⟨.polynomial 25,[0, 319, 309],⟨areaIndex (0,1,4),true,(356227/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 317, 308],⟨areaIndex (0,1,9),true,(88343/250000)⟩⟩, .regular ⟨.polynomial 27,[311, 3, 295],⟨areaIndex (1,4,5),true,(165351/500000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 310, 224],⟨areaIndex (1,5,9),true,(276743/500000)⟩⟩, .regular ⟨.polynomial 45,[303, 318, 1, 308, 316, 306, 13],⟨areaIndex (2,5,7),true,(149609/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[15, 314, 1, 303, 315, 298, 290],⟨areaIndex (4,8,9),true,(109903/1000000)⟩⟩, .regular ⟨.polynomial 39,[56, 322, 329, 313, 5, 300, 267],⟨areaIndex (4,7,9),true,(115157/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 307, 228],⟨areaIndex (2,5,9),true,(369529/1000000)⟩⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (4,5,9),false,(630471/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(630471/1000000)⟩, ⟨areaIndex (2,5,9),true,(369529/1000000)⟩, ⟨areaIndex (4,7,9),true,(115157/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(109903/1000000)⟩, ⟨areaIndex (2,5,7),true,(149609/1000000)⟩, ⟨areaIndex (1,5,9),true,(276743/500000)⟩,
   ⟨areaIndex (1,4,5),true,(165351/500000)⟩, ⟨areaIndex (0,1,9),true,(88343/250000)⟩, ⟨areaIndex (0,1,4),true,(356227/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(170227/1000000)⟩, ⟨areaIndex (1,5,8),true,(72351/500000)⟩, ⟨areaIndex (0,1,7),true,(41843/250000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[298, 316, 325, 11, 326, 10, 300],⟨areaIndex (5,7,8),true,(3119/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[290, 3, 310, 312, 339, 9, 8],⟨areaIndex (0,1,7),true,(167377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[2, 302, 5, 304, 10, 337, 9],⟨areaIndex (0,1,8),true,(34047/200000)⟩⟩, .regular ⟨.polynomial 25,[0, 331, 321],⟨areaIndex (0,1,4),true,(71247/200000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 329, 320],⟨areaIndex (0,1,9),true,(353377/1000000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (1,3,4),false,(128753/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(128753/200000)⟩, ⟨areaIndex (0,1,9),true,(353377/1000000)⟩, ⟨areaIndex (0,1,4),true,(71247/200000)⟩,
   ⟨areaIndex (0,1,8),true,(34047/200000)⟩, ⟨areaIndex (0,1,7),true,(167377/1000000)⟩, ⟨areaIndex (5,7,8),true,(3119/31250)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(353377/1000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),false,(128753/200000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(339317/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(3119/31250)⟩,
   ⟨areaIndex (7,8,9),true,(48439/500000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppppmmStage0
