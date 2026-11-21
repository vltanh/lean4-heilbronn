module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmppppmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppppmmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((192901/1000000),(721/1000)), ((115227/1000000),(201211/500000)), ((211417/500000),(881577/1000000)), ((612591/1000000),(907/1000)), ((327023/1000000),(405551/500000)), ((612591/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((461377/1000000),(213313/250000)), ((152587/1000000),(71041/125000)), ((115227/1000000),(675717/1000000)), ((344987/1000000),(896287/1000000)), ((71/100),(1)), ((121349/1000000),(118333/200000))]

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
  [⟨areaIndex (3,5,9),false,(812621/1000000)⟩, ⟨areaIndex (2,4,9),false,(126770803063/200000000000)⟩, ⟨areaIndex (2,3,4),false,(664066577/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(190589756591/200000000000)⟩, ⟨areaIndex (1,4,5),false,(405551/500000)⟩, ⟨areaIndex (1,3,5),false,(989283889/1000000000)⟩,
   ⟨areaIndex (0,3,5),false,(807099/1000000)⟩, ⟨areaIndex (0,2,9),false,(66631276461/100000000000)⟩, ⟨areaIndex (0,2,3),false,(442486661/500000000)⟩,
   ⟨areaIndex (0,1,9),false,(141219423191/200000000000)⟩, ⟨areaIndex (0,1,3),false,(198962623/250000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(327023/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(97519668119/1000000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(612591/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(353754269/1000000000)⟩,
   ⟨areaIndex (0,2,3),true,(18518010073/50000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(24126061963/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (812621/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (126770803063/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (664066577/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (190589756591/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (405551/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989283889/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (807099/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (66631276461/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (141219423191/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (327023/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (97519668119/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (612591/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (353754269/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (18518010073/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (24126061963/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 9 2 3 4 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 0 1 7 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 7 9 0 1 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 7 9 0 2 3 4

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,1,7,9)

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (1,4,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,5,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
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

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,1,4) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,1,9) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,4,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,3,4) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (3,5,9) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 7 0 1 3 4

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 4 8 1 2 3 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 4 8 1 3 5 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 5 9 0 1 4 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 7 9 0 1 3 4

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,1,4,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,4,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,4,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (2,4,5) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 2 4 3 5 8 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (3,5,8,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 7 1 3 4 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hbox hs,
   clause16_holds S hbox hs,
   clause17_holds S hbox hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[29, 28, 12],⟨areaIndex (1,5,9),true,(283519/1000000)⟩⟩, .regular ⟨.polynomial 1,[51, 28, 45, 37, 9],⟨areaIndex (1,2,4),true,(28169/200000)⟩⟩,
   .regular ⟨.polynomial 2,[47, 25, 46, 27, 4],⟨areaIndex (0,2,7),true,(101409/1000000)⟩⟩, .regular ⟨.polynomial 3,[29, 26, 28, 27, 5],⟨areaIndex (2,5,7),true,(14299/100000)⟩⟩,
   .regular ⟨.polynomial 4,[53, 20, 46, 35, 9],⟨areaIndex (0,3,9),true,(5869/40000)⟩⟩, .regular ⟨.polynomial 5,[38, 16, 4, 22, 5],⟨areaIndex (1,5,8),true,(51277/500000)⟩⟩,
   .regular ⟨.polynomial 6,[32, 17, 28, 23, 6],⟨areaIndex (2,5,8),true,(55677/500000)⟩⟩, .regular ⟨.polynomial 7,[34, 44, 30, 2, 32, 46, 14],⟨areaIndex (3,4,7),true,(98361/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 52, 45, 6, 54, 31, 9],⟨areaIndex (0,1,7),true,(113503/1000000)⟩⟩, .regular ⟨.polynomial 9,[42, 46, 51, 37, 56, 24, 19],⟨areaIndex (5,7,9),true,(23011/200000)⟩⟩,
   .regular ⟨.polynomial 10,[37, 47, 53, 31, 54, 25, 18],⟨areaIndex (4,7,9),true,(47907/500000)⟩⟩, .regular ⟨.polynomial 11,[2, 48, 39],⟨areaIndex (0,1,9),true,(299503/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(299503/1000000)⟩, ⟨areaIndex (4,7,9),true,(47907/500000)⟩, ⟨areaIndex (5,7,9),true,(23011/200000)⟩,
   ⟨areaIndex (0,1,7),true,(113503/1000000)⟩, ⟨areaIndex (3,4,7),true,(98361/1000000)⟩, ⟨areaIndex (2,5,8),true,(55677/500000)⟩,
   ⟨areaIndex (1,5,8),true,(51277/500000)⟩, ⟨areaIndex (0,3,9),true,(5869/40000)⟩, ⟨areaIndex (2,5,7),true,(14299/100000)⟩,
   ⟨areaIndex (0,2,7),true,(101409/1000000)⟩, ⟨areaIndex (1,2,4),true,(28169/200000)⟩, ⟨areaIndex (1,5,9),true,(283519/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[42, 6, 26],⟨areaIndex (1,4,5),true,(144277/500000)⟩⟩, .regular ⟨.polynomial 13,[38, 36, 5],⟨areaIndex (2,3,4),true,(284361/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 35, 4],⟨areaIndex (2,5,9),true,(70209/200000)⟩⟩, .regular ⟨.polynomial 15,[58],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 16,[64],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (4,5,9),false,(129791/200000)⟩⟩,
   .regular ⟨.polynomial 18,[54],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 19,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[27, 41, 57, 17, 63, 6, 38],⟨areaIndex (3,4,7),true,(145669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[28, 42, 58, 18, 63, 47, 37],⟨areaIndex (3,5,7),true,(336923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[29, 43, 59, 19, 60, 15, 33],⟨areaIndex (5,7,8),true,(95561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[27, 37, 17, 53, 59, 9, 49],⟨areaIndex (2,3,8),true,(327261/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(327261/1000000)⟩, ⟨areaIndex (5,7,8),true,(95561/1000000)⟩, ⟨areaIndex (3,5,7),true,(336923/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(145669/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (4,5,9),false,(129791/200000)⟩, ⟨areaIndex (1,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩,
   ⟨areaIndex (2,5,9),true,(70209/200000)⟩, ⟨areaIndex (2,3,4),true,(284361/1000000)⟩, ⟨areaIndex (1,4,5),true,(144277/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[28, 38, 18, 54, 59, 47, 20],⟨areaIndex (2,7,8),true,(98731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[29, 39, 19, 55, 57, 4, 3],⟨areaIndex (3,7,8),true,(127627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[30, 40, 20, 56, 57, 44, 42],⟨areaIndex (3,8,9),true,(135653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[29, 6, 50, 52, 8, 60, 14],⟨areaIndex (1,5,7),true,(20441/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[30, 7, 51, 53, 8, 48],⟨areaIndex (3,5,7),false,(159983/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[30, 18, 50, 52, 79, 77, 17],⟨areaIndex (0,1,7),true,(37647/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 7, 4, 47, 63, 2],⟨areaIndex (1,5,8),true,(2172/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[13, 42, 44, 45, 79, 78, 19],⟨areaIndex (0,1,8),true,(2332/15625)⟩⟩,
   .regular ⟨.polynomial 20,[7, 9],⟨areaIndex (2,3,5),true,(350571/500000)⟩⟩, .regular ⟨.polynomial 21,[1, 73, 63],⟨areaIndex (0,1,4),true,(20953/62500)⟩⟩,
   .regular ⟨.polynomial 22,[4, 71, 62],⟨areaIndex (0,1,9),true,(84147/250000)⟩⟩, .regular ⟨.polynomial 23,[65, 4, 49],⟨areaIndex (1,4,5),true,(20313/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(20313/62500)⟩, ⟨areaIndex (0,1,9),true,(84147/250000)⟩, ⟨areaIndex (0,1,4),true,(20953/62500)⟩,
   ⟨areaIndex (2,3,5),true,(350571/500000)⟩, ⟨areaIndex (0,1,8),true,(2332/15625)⟩, ⟨areaIndex (1,5,8),true,(2172/15625)⟩,
   ⟨areaIndex (0,1,7),true,(37647/250000)⟩, ⟨areaIndex (3,5,7),false,(159983/250000)⟩, ⟨areaIndex (1,5,7),true,(20441/62500)⟩,
   ⟨areaIndex (3,8,9),true,(135653/1000000)⟩, ⟨areaIndex (3,7,8),true,(127627/1000000)⟩, ⟨areaIndex (2,7,8),true,(98731/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 0,[8, 64, 26],⟨areaIndex (1,5,9),true,(535111/1000000)⟩⟩, .regular ⟨.polynomial 24,[62, 60, 16],⟨areaIndex (2,3,4),true,(331669/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[55, 11, 49],⟨areaIndex (3,5,9),true,(321653/1000000)⟩⟩, .regular ⟨.polynomial 26,[86, 70, 4, 72, 42],⟨areaIndex (0,1,3),true,(243599/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 63, 65, 64, 42],⟨areaIndex (2,5,7),true,(14399/100000)⟩⟩, .regular ⟨.polynomial 27,[77, 61, 74, 3, 21],⟨areaIndex (1,3,4),true,(252617/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[89, 3, 84, 5, 47],⟨areaIndex (0,5,9),true,(3623/20000)⟩⟩, .regular ⟨.polynomial 29,[10, 20, 2, 60, 14],⟨areaIndex (2,5,8),true,(125627/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 67, 87, 79, 10, 69, 27],⟨areaIndex (0,2,7),true,(110651/1000000)⟩⟩, .regular ⟨.polynomial 31,[81, 59, 12, 75, 26, 64, 50],⟨areaIndex (2,4,8),true,(3699/31250)⟩⟩,
   .regular ⟨.polynomial 32,[7, 76, 9, 65, 77, 60, 51],⟨areaIndex (4,8,9),true,(10677/100000)⟩⟩, .regular ⟨.polynomial 33,[13, 58, 77, 4, 87, 10, 29],⟨areaIndex (0,1,8),true,(4709/31250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(4709/31250)⟩, ⟨areaIndex (4,8,9),true,(10677/100000)⟩, ⟨areaIndex (2,4,8),true,(3699/31250)⟩,
   ⟨areaIndex (0,2,7),true,(110651/1000000)⟩, ⟨areaIndex (2,5,8),true,(125627/1000000)⟩, ⟨areaIndex (0,5,9),true,(3623/20000)⟩,
   ⟨areaIndex (1,3,4),true,(252617/1000000)⟩, ⟨areaIndex (2,5,7),true,(14399/100000)⟩, ⟨areaIndex (0,1,3),true,(243599/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(321653/1000000)⟩, ⟨areaIndex (2,3,4),true,(331669/1000000)⟩, ⟨areaIndex (1,5,9),true,(535111/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 34,[6, 85, 91, 76, 14, 63, 32],⟨areaIndex (4,7,9),true,(55907/500000)⟩⟩, .regular ⟨.polynomial 9,[82, 86, 91, 77, 96, 64, 33],⟨areaIndex (5,7,9),true,(126999/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 90, 80],⟨areaIndex (0,1,4),true,(21043/62500)⟩⟩, .regular ⟨.polynomial 36,[5, 7, 65],⟨areaIndex (2,4,5),true,(67399/200000)⟩⟩,
   .regular ⟨.polynomial 37,[75, 73, 3],⟨areaIndex (2,4,9),true,(148907/500000)⟩⟩, .regular ⟨.polynomial 14,[12, 74, 3],⟨areaIndex (2,5,9),true,(363989/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3],⟨areaIndex (1,3,4),false,(41457/62500)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (4,5,9),false,(636011/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[18],⟨areaIndex (2,4,5),false,(668331/1000000)⟩⟩, .regular ⟨.polynomial 38,[5],⟨areaIndex (2,3,4),false,(132601/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[67, 86, 95, 28, 96, 27, 69],⟨areaIndex (5,7,8),true,(99059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[66, 80, 96, 14, 102, 21, 77],⟨areaIndex (3,4,7),true,(9517/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(9517/62500)⟩, ⟨areaIndex (5,7,8),true,(99059/1000000)⟩, ⟨areaIndex (2,3,4),false,(132601/200000)⟩,
   ⟨areaIndex (2,4,5),false,(668331/1000000)⟩, ⟨areaIndex (4,5,9),false,(636011/1000000)⟩, ⟨areaIndex (1,3,4),false,(41457/62500)⟩,
   ⟨areaIndex (2,5,9),true,(363989/1000000)⟩, ⟨areaIndex (2,4,9),true,(148907/500000)⟩, ⟨areaIndex (2,4,5),true,(67399/200000)⟩,
   ⟨areaIndex (0,1,4),true,(21043/62500)⟩, ⟨areaIndex (5,7,9),true,(126999/1000000)⟩, ⟨areaIndex (4,7,9),true,(55907/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[67, 81, 97, 15, 101, 36, 33],⟨areaIndex (3,7,8),true,(132779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[67, 78, 99, 102, 98, 76, 11],⟨areaIndex (7,8,9),true,(96917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[66, 76, 31, 92, 98, 24, 29],⟨areaIndex (2,3,8),true,(84107/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[67, 77, 32, 93, 98, 86, 22],⟨areaIndex (2,7,8),true,(49423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[68, 78, 33, 94, 95, 82, 25],⟨areaIndex (3,8,9),true,(140543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 5, 88, 90, 46, 98, 29],⟨areaIndex (1,5,7),true,(166123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 6, 89, 91, 33, 14],⟨areaIndex (2,5,7),true,(145619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 7, 90, 92, 47, 87],⟨areaIndex (3,5,7),false,(127901/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[69, 19, 89, 91, 118, 17, 33],⟨areaIndex (0,1,7),true,(164493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 10, 8, 86, 102, 3],⟨areaIndex (1,5,8),true,(71603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 11, 9, 87, 37, 3],⟨areaIndex (2,5,8),true,(129783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[15, 82, 24, 85, 20, 118, 36],⟨areaIndex (0,1,8),true,(164251/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(164251/1000000)⟩, ⟨areaIndex (2,5,8),true,(129783/1000000)⟩, ⟨areaIndex (1,5,8),true,(71603/500000)⟩,
   ⟨areaIndex (0,1,7),true,(164493/1000000)⟩, ⟨areaIndex (3,5,7),false,(127901/200000)⟩, ⟨areaIndex (2,5,7),true,(145619/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(166123/500000)⟩, ⟨areaIndex (3,8,9),true,(140543/1000000)⟩, ⟨areaIndex (2,7,8),true,(49423/500000)⟩,
   ⟨areaIndex (2,3,8),true,(84107/250000)⟩, ⟨areaIndex (7,8,9),true,(96917/1000000)⟩, ⟨areaIndex (3,7,8),true,(132779/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 20,[8, 13],⟨areaIndex (2,3,5),true,(140951/200000)⟩⟩, .regular ⟨.polynomial 21,[1, 113, 103],⟨areaIndex (0,1,4),true,(350251/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 111, 102],⟨areaIndex (0,1,9),true,(350493/1000000)⟩⟩, .regular ⟨.polynomial 23,[105, 5, 89],⟨areaIndex (1,4,5),true,(164603/500000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 104, 26],⟨areaIndex (1,5,9),true,(110449/200000)⟩⟩, .regular ⟨.polynomial 24,[102, 100, 17],⟨areaIndex (2,3,4),true,(10571/31250)⟩⟩,
   .regular ⟨.polynomial 39,[32, 7, 92],⟨areaIndex (2,4,5),true,(341151/1000000)⟩⟩, .regular ⟨.polynomial 25,[96, 14, 90],⟨areaIndex (3,5,9),true,(326543/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[127, 111, 5, 113, 83],⟨areaIndex (0,1,3),true,(126269/500000)⟩⟩, .regular ⟨.polynomial 3,[8, 104, 106, 2, 23],⟨areaIndex (2,5,7),true,(146709/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[118, 102, 115, 4, 62],⟨areaIndex (1,3,4),true,(257077/1000000)⟩⟩, .regular ⟨.polynomial 29,[10, 24, 1, 100, 15],⟨areaIndex (2,5,8),true,(130501/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(130501/1000000)⟩, ⟨areaIndex (1,3,4),true,(257077/1000000)⟩, ⟨areaIndex (2,5,7),true,(146709/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(126269/500000)⟩, ⟨areaIndex (3,5,9),true,(326543/1000000)⟩, ⟨areaIndex (2,4,5),true,(341151/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(10571/31250)⟩, ⟨areaIndex (1,5,9),true,(110449/200000)⟩, ⟨areaIndex (1,4,5),true,(164603/500000)⟩,
   ⟨areaIndex (0,1,9),true,(350493/1000000)⟩, ⟨areaIndex (0,1,4),true,(350251/1000000)⟩, ⟨areaIndex (2,3,5),true,(140951/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 40,[101, 31, 95, 6, 4, 38, 27],⟨areaIndex (3,8,9),true,(146347/1000000)⟩⟩, .regular ⟨.polynomial 30,[4, 108, 128, 120, 11, 110, 30],⟨areaIndex (0,2,7),true,(123631/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[122, 100, 13, 116, 67, 105, 91],⟨areaIndex (2,4,8),true,(29677/250000)⟩⟩, .regular ⟨.polynomial 32,[7, 117, 10, 106, 118, 101, 92],⟨areaIndex (4,8,9),true,(2721/25000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 125, 131, 116, 14, 103, 72],⟨areaIndex (4,7,9),true,(4573/40000)⟩⟩, .regular ⟨.polynomial 36,[2, 5, 103],⟨areaIndex (2,4,5),true,(342209/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[113, 111, 1],⟨areaIndex (2,4,9),true,(12013/40000)⟩⟩, .regular ⟨.polynomial 14,[9, 112, 41],⟨areaIndex (2,5,9),true,(91677/250000)⟩⟩,
   .regular ⟨.polynomial 41,[109, 7, 103],⟨areaIndex (3,5,9),true,(332347/1000000)⟩⟩, .regular ⟨.polynomial 16,[19],⟨areaIndex (1,3,4),false,(649749/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (4,5,9),false,(158323/250000)⟩⟩, .regular ⟨.polynomial 38,[17],⟨areaIndex (2,4,5),false,(20679/31250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(20679/31250)⟩, ⟨areaIndex (4,5,9),false,(158323/250000)⟩, ⟨areaIndex (1,3,4),false,(649749/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(332347/1000000)⟩, ⟨areaIndex (2,5,9),true,(91677/250000)⟩, ⟨areaIndex (2,4,9),true,(12013/40000)⟩,
   ⟨areaIndex (2,4,5),true,(342209/1000000)⟩, ⟨areaIndex (4,7,9),true,(4573/40000)⟩, ⟨areaIndex (4,8,9),true,(2721/25000)⟩,
   ⟨areaIndex (2,4,8),true,(29677/250000)⟩, ⟨areaIndex (0,2,7),true,(123631/1000000)⟩, ⟨areaIndex (3,8,9),true,(146347/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 38,[6],⟨areaIndex (2,3,4),false,(657791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[106, 125, 134, 28, 135, 27, 108],⟨areaIndex (5,7,8),true,(24903/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[105, 119, 135, 12, 141, 20, 116],⟨areaIndex (3,4,7),true,(76597/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[106, 120, 136, 13, 140, 36, 14],⟨areaIndex (3,7,8),true,(68437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[104, 114, 30, 130, 136, 22, 27],⟨areaIndex (2,3,8),true,(338281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[105, 115, 31, 131, 136, 124, 19],⟨areaIndex (2,7,8),true,(49579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 3, 125, 127, 83, 135, 26],⟨areaIndex (1,5,7),true,(166631/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 126, 128, 30, 13],⟨areaIndex (2,5,7),true,(74011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 127, 129, 84, 124],⟨areaIndex (3,5,7),false,(79673/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[106, 16, 126, 128, 155, 31, 30],⟨areaIndex (0,1,7),true,(42131/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 8, 6, 123, 139, 3],⟨areaIndex (1,5,8),true,(144363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 9, 7, 124, 34, 3],⟨areaIndex (2,5,8),true,(65869/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(65869/500000)⟩, ⟨areaIndex (1,5,8),true,(144363/1000000)⟩, ⟨areaIndex (0,1,7),true,(42131/250000)⟩,
   ⟨areaIndex (3,5,7),false,(79673/125000)⟩, ⟨areaIndex (2,5,7),true,(74011/500000)⟩, ⟨areaIndex (1,5,7),true,(166631/500000)⟩,
   ⟨areaIndex (2,7,8),true,(49579/500000)⟩, ⟨areaIndex (2,3,8),true,(338281/1000000)⟩, ⟨areaIndex (3,7,8),true,(68437/500000)⟩,
   ⟨areaIndex (3,4,7),true,(76597/500000)⟩, ⟨areaIndex (5,7,8),true,(24903/250000)⟩, ⟨areaIndex (2,3,4),false,(657791/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[13, 119, 20, 122, 34, 155, 33],⟨areaIndex (0,1,8),true,(168591/1000000)⟩⟩, .regular ⟨.polynomial 20,[7, 11],⟨areaIndex (2,3,5),true,(35281/50000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 150, 140],⟨areaIndex (0,1,4),true,(354591/1000000)⟩⟩, .regular ⟨.polynomial 22,[5, 148, 139],⟨areaIndex (0,1,9),true,(88631/250000)⟩⟩,
   .regular ⟨.polynomial 23,[142, 5, 126],⟨areaIndex (1,4,5),true,(330363/1000000)⟩⟩, .regular ⟨.polynomial 0,[10, 141, 63],⟨areaIndex (1,5,9),true,(553261/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[139, 137, 15],⟨areaIndex (2,3,4),true,(169597/500000)⟩⟩, .regular ⟨.polynomial 39,[28, 7, 129],⟨areaIndex (2,4,5),true,(171723/500000)⟩⟩,
   .regular ⟨.polynomial 26,[163, 147, 4, 149, 119],⟨areaIndex (0,1,3),true,(255129/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 140, 142, 1, 20],⟨areaIndex (2,5,7),true,(148319/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[154, 138, 151, 3, 98],⟨areaIndex (1,3,4),true,(2577/10000)⟩⟩, .regular ⟨.polynomial 29,[9, 21, 1, 136, 14],⟨areaIndex (2,5,8),true,(131917/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(131917/1000000)⟩, ⟨areaIndex (1,3,4),true,(2577/10000)⟩, ⟨areaIndex (2,5,7),true,(148319/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(255129/1000000)⟩, ⟨areaIndex (2,4,5),true,(171723/500000)⟩, ⟨areaIndex (2,3,4),true,(169597/500000)⟩,
   ⟨areaIndex (1,5,9),true,(553261/1000000)⟩, ⟨areaIndex (1,4,5),true,(330363/1000000)⟩, ⟨areaIndex (0,1,9),true,(88631/250000)⟩,
   ⟨areaIndex (0,1,4),true,(354591/1000000)⟩, ⟨areaIndex (2,3,5),true,(35281/50000)⟩, ⟨areaIndex (0,1,8),true,(168591/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 40,[137, 29, 131, 5, 27, 33, 24],⟨areaIndex (3,8,9),true,(74749/500000)⟩⟩, .regular ⟨.polynomial 30,[4, 144, 164, 156, 10, 146, 27],⟨areaIndex (0,2,7),true,(31801/250000)⟩⟩,
   .regular ⟨.polynomial 31,[158, 136, 12, 152, 103, 141, 127],⟨areaIndex (2,4,8),true,(118789/1000000)⟩⟩, .regular ⟨.polynomial 32,[30, 153, 9, 142, 154, 137, 128],⟨areaIndex (4,8,9),true,(109481/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 161, 167, 152, 13, 139, 108],⟨areaIndex (4,7,9),true,(22993/200000)⟩⟩, .regular ⟨.polynomial 36,[2, 5, 139],⟨areaIndex (2,4,5),true,(171853/500000)⟩⟩,
   .regular ⟨.polynomial 37,[149, 147, 1],⟨areaIndex (2,4,9),true,(60193/200000)⟩⟩, .regular ⟨.polynomial 14,[9, 148, 77],⟨areaIndex (2,5,9),true,(184159/500000)⟩⟩,
   .regular ⟨.polynomial 41,[145, 7, 139],⟨areaIndex (3,5,9),true,(167749/500000)⟩⟩, .regular ⟨.polynomial 16,[18],⟨areaIndex (1,3,4),false,(645409/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (4,5,9),false,(315841/500000)⟩⟩, .regular ⟨.polynomial 38,[16],⟨areaIndex (2,4,5),false,(330403/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(330403/500000)⟩, ⟨areaIndex (4,5,9),false,(315841/500000)⟩, ⟨areaIndex (1,3,4),false,(645409/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(167749/500000)⟩, ⟨areaIndex (2,5,9),true,(184159/500000)⟩, ⟨areaIndex (2,4,9),true,(60193/200000)⟩,
   ⟨areaIndex (2,4,5),true,(171853/500000)⟩, ⟨areaIndex (4,7,9),true,(22993/200000)⟩, ⟨areaIndex (4,8,9),true,(109481/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(118789/1000000)⟩, ⟨areaIndex (0,2,7),true,(31801/250000)⟩, ⟨areaIndex (3,8,9),true,(74749/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 38,[6],⟨areaIndex (2,3,4),false,(328147/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[142, 161, 170, 27, 171, 26, 144],⟨areaIndex (5,7,8),true,(19953/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[141, 155, 171, 12, 177, 19, 152],⟨areaIndex (3,4,7),true,(153323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[142, 156, 172, 13, 176, 34, 14],⟨areaIndex (3,7,8),true,(6901/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[140, 150, 29, 166, 172, 21, 26],⟨areaIndex (2,3,8),true,(338629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[141, 151, 30, 167, 172, 160, 19],⟨areaIndex (2,7,8),true,(49671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 3, 161, 163, 119, 171, 25],⟨areaIndex (1,5,7),true,(333549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 162, 164, 29, 13],⟨areaIndex (2,5,7),true,(74347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 163, 165, 120, 160],⟨areaIndex (3,5,7),false,(636769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[142, 16, 162, 164, 191, 30, 29],⟨areaIndex (0,1,7),true,(21219/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 8, 6, 159, 175, 3],⟨areaIndex (1,5,8),true,(144691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 9, 7, 160, 33, 3],⟨areaIndex (2,5,8),true,(33067/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(33067/250000)⟩, ⟨areaIndex (1,5,8),true,(144691/1000000)⟩, ⟨areaIndex (0,1,7),true,(21219/125000)⟩,
   ⟨areaIndex (3,5,7),false,(636769/1000000)⟩, ⟨areaIndex (2,5,7),true,(74347/500000)⟩, ⟨areaIndex (1,5,7),true,(333549/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(49671/500000)⟩, ⟨areaIndex (2,3,8),true,(338629/1000000)⟩, ⟨areaIndex (3,7,8),true,(6901/50000)⟩,
   ⟨areaIndex (3,4,7),true,(153323/1000000)⟩, ⟨areaIndex (5,7,8),true,(19953/200000)⟩, ⟨areaIndex (2,3,4),false,(328147/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[13, 155, 20, 158, 33, 191, 32],⟨areaIndex (0,1,8),true,(5313/31250)⟩⟩, .regular ⟨.polynomial 20,[7, 11],⟨areaIndex (2,3,5),true,(705957/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 186, 176],⟨areaIndex (0,1,4),true,(22251/62500)⟩⟩, .regular ⟨.polynomial 22,[5, 184, 175],⟨areaIndex (0,1,9),true,(44469/125000)⟩⟩,
   .regular ⟨.polynomial 23,[178, 5, 162],⟨areaIndex (1,4,5),true,(330691/1000000)⟩⟩, .regular ⟨.polynomial 0,[10, 177, 99],⟨areaIndex (1,5,9),true,(138387/250000)⟩⟩,
   .regular ⟨.polynomial 24,[175, 173, 15],⟨areaIndex (2,3,4),true,(339323/1000000)⟩⟩, .regular ⟨.polynomial 39,[28, 7, 165],⟨areaIndex (2,4,5),true,(344057/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[199, 183, 4, 185, 155],⟨areaIndex (0,1,3),true,(127959/500000)⟩⟩, .regular ⟨.polynomial 3,[7, 176, 178, 1, 20],⟨areaIndex (2,5,7),true,(18599/125000)⟩⟩,
   .regular ⟨.polynomial 27,[190, 174, 187, 3, 134],⟨areaIndex (1,3,4),true,(257787/1000000)⟩⟩, .regular ⟨.polynomial 29,[9, 21, 1, 172, 14],⟨areaIndex (2,5,8),true,(26467/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(26467/200000)⟩, ⟨areaIndex (1,3,4),true,(257787/1000000)⟩, ⟨areaIndex (2,5,7),true,(18599/125000)⟩,
   ⟨areaIndex (0,1,3),true,(127959/500000)⟩, ⟨areaIndex (2,4,5),true,(344057/1000000)⟩, ⟨areaIndex (2,3,4),true,(339323/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(138387/250000)⟩, ⟨areaIndex (1,4,5),true,(330691/1000000)⟩, ⟨areaIndex (0,1,9),true,(44469/125000)⟩,
   ⟨areaIndex (0,1,4),true,(22251/62500)⟩, ⟨areaIndex (2,3,5),true,(705957/1000000)⟩, ⟨areaIndex (0,1,8),true,(5313/31250)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 40,[173, 29, 167, 5, 27, 33, 24],⟨areaIndex (3,8,9),true,(75211/500000)⟩⟩, .regular ⟨.polynomial 30,[4, 180, 200, 192, 10, 182, 27],⟨areaIndex (0,2,7),true,(64189/500000)⟩⟩,
   .regular ⟨.polynomial 42,[178, 193, 9, 183, 191, 181, 28],⟨areaIndex (2,5,7),true,(74661/500000)⟩⟩, .regular ⟨.polynomial 31,[195, 173, 13, 189, 140, 178, 164],⟨areaIndex (2,4,8),true,(118821/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[31, 190, 10, 179, 191, 174, 165],⟨areaIndex (4,8,9),true,(27451/250000)⟩⟩, .regular ⟨.polynomial 34,[6, 198, 204, 189, 14, 176, 145],⟨areaIndex (4,7,9),true,(2879/25000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 6, 176],⟨areaIndex (2,4,5),true,(86039/250000)⟩⟩, .regular ⟨.polynomial 37,[186, 184, 1],⟨areaIndex (2,4,9),true,(7529/25000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 185, 114],⟨areaIndex (2,5,9),true,(369321/1000000)⟩⟩, .regular ⟨.polynomial 41,[182, 8, 176],⟨areaIndex (3,5,9),true,(168211/500000)⟩⟩,
   .regular ⟨.polynomial 16,[19],⟨areaIndex (1,3,4),false,(40249/62500)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (4,5,9),false,(630679/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(630679/1000000)⟩, ⟨areaIndex (1,3,4),false,(40249/62500)⟩, ⟨areaIndex (3,5,9),true,(168211/500000)⟩,
   ⟨areaIndex (2,5,9),true,(369321/1000000)⟩, ⟨areaIndex (2,4,9),true,(7529/25000)⟩, ⟨areaIndex (2,4,5),true,(86039/250000)⟩,
   ⟨areaIndex (4,7,9),true,(2879/25000)⟩, ⟨areaIndex (4,8,9),true,(27451/250000)⟩, ⟨areaIndex (2,4,8),true,(118821/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(74661/500000)⟩, ⟨areaIndex (0,2,7),true,(64189/500000)⟩, ⟨areaIndex (3,8,9),true,(75211/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 38,[17],⟨areaIndex (2,4,5),false,(660677/1000000)⟩⟩, .regular ⟨.polynomial 38,[6],⟨areaIndex (2,3,4),false,(163961/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[179, 198, 207, 28, 208, 27, 181],⟨areaIndex (5,7,8),true,(3119/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[178, 192, 208, 13, 214, 20, 189],⟨areaIndex (3,4,7),true,(153341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[179, 193, 209, 14, 213, 35, 15],⟨areaIndex (3,7,8),true,(69173/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[177, 187, 30, 203, 209, 22, 27],⟨areaIndex (2,3,8),true,(67743/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[178, 188, 31, 204, 209, 197, 15],⟨areaIndex (2,7,8),true,(99457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 3, 198, 200, 156, 208, 26],⟨areaIndex (1,5,7),true,(333633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 4, 199, 201, 156, 196],⟨areaIndex (3,5,7),false,(79573/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[178, 15, 198, 200, 227, 30, 29],⟨areaIndex (0,1,7),true,(170141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 7, 5, 195, 211, 2],⟨areaIndex (1,5,8),true,(144787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[11, 190, 18, 193, 32, 226, 31],⟨areaIndex (0,1,8),true,(170529/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(170529/1000000)⟩, ⟨areaIndex (1,5,8),true,(144787/1000000)⟩, ⟨areaIndex (0,1,7),true,(170141/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(79573/125000)⟩, ⟨areaIndex (1,5,7),true,(333633/1000000)⟩, ⟨areaIndex (2,7,8),true,(99457/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(67743/200000)⟩, ⟨areaIndex (3,7,8),true,(69173/500000)⟩, ⟨areaIndex (3,4,7),true,(153341/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(3119/31250)⟩, ⟨areaIndex (2,3,4),false,(163961/250000)⟩, ⟨areaIndex (2,4,5),false,(660677/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 20,[5, 9],⟨areaIndex (2,3,5),true,(141223/200000)⟩⟩, .regular ⟨.polynomial 21,[1, 221, 211],⟨areaIndex (0,1,4),true,(356529/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 219, 210],⟨areaIndex (0,1,9),true,(356141/1000000)⟩⟩, .regular ⟨.polynomial 23,[213, 4, 197],⟨areaIndex (1,4,5),true,(330787/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[8, 212, 134],⟨areaIndex (1,5,9),true,(17301/31250)⟩⟩, .regular ⟨.polynomial 24,[210, 208, 13],⟨areaIndex (2,3,4),true,(339341/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[233, 217, 3, 219, 189],⟨areaIndex (0,1,3),true,(32021/125000)⟩⟩, .regular ⟨.polynomial 27,[223, 207, 220, 1, 167],⟨areaIndex (1,3,4),true,(257799/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 17, 29, 205, 11],⟨areaIndex (2,5,8),true,(33131/250000)⟩⟩, .regular ⟨.polynomial 40,[206, 25, 200, 3, 23, 29, 20],⟨areaIndex (3,8,9),true,(18833/125000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 213, 233, 225, 8, 215, 23],⟨areaIndex (0,2,7),true,(128773/1000000)⟩⟩, .regular ⟨.polynomial 42,[211, 226, 7, 216, 224, 214, 24],⟨areaIndex (2,5,7),true,(149667/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(149667/1000000)⟩, ⟨areaIndex (0,2,7),true,(128773/1000000)⟩, ⟨areaIndex (3,8,9),true,(18833/125000)⟩,
   ⟨areaIndex (2,5,8),true,(33131/250000)⟩, ⟨areaIndex (1,3,4),true,(257799/1000000)⟩, ⟨areaIndex (0,1,3),true,(32021/125000)⟩,
   ⟨areaIndex (2,3,4),true,(339341/1000000)⟩, ⟨areaIndex (1,5,9),true,(17301/31250)⟩, ⟨areaIndex (1,4,5),true,(330787/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(356141/1000000)⟩, ⟨areaIndex (0,1,4),true,(356529/1000000)⟩, ⟨areaIndex (2,3,5),true,(141223/200000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 31,[228, 206, 11, 222, 173, 211, 197],⟨areaIndex (2,4,8),true,(29709/250000)⟩⟩, .regular ⟨.polynomial 32,[27, 223, 8, 212, 224, 207, 198],⟨areaIndex (4,8,9),true,(109899/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 231, 237, 222, 12, 209, 178],⟨areaIndex (4,7,9),true,(28807/250000)⟩⟩, .regular ⟨.polynomial 36,[2, 6, 209],⟨areaIndex (2,4,5),true,(8609/25000)⟩⟩,
   .regular ⟨.polynomial 37,[219, 217, 1],⟨areaIndex (2,4,9),true,(75307/250000)⟩⟩, .regular ⟨.polynomial 14,[5, 218, 147],⟨areaIndex (2,5,9),true,(184833/500000)⟩⟩,
   .regular ⟨.polynomial 41,[215, 8, 209],⟨areaIndex (3,5,9),true,(42083/125000)⟩⟩, .regular ⟨.polynomial 16,[17],⟨areaIndex (1,3,4),false,(643471/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (4,5,9),false,(315167/500000)⟩⟩, .regular ⟨.polynomial 38,[15],⟨areaIndex (2,4,5),false,(660659/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[6],⟨areaIndex (2,3,4),false,(16391/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[212, 231, 240, 25, 241, 24, 214],⟨areaIndex (5,7,8),true,(4991/50000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(4991/50000)⟩, ⟨areaIndex (2,3,4),false,(16391/25000)⟩, ⟨areaIndex (2,4,5),false,(660659/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(315167/500000)⟩, ⟨areaIndex (1,3,4),false,(643471/1000000)⟩, ⟨areaIndex (3,5,9),true,(42083/125000)⟩,
   ⟨areaIndex (2,5,9),true,(184833/500000)⟩, ⟨areaIndex (2,4,9),true,(75307/250000)⟩, ⟨areaIndex (2,4,5),true,(8609/25000)⟩,
   ⟨areaIndex (4,7,9),true,(28807/250000)⟩, ⟨areaIndex (4,8,9),true,(109899/1000000)⟩, ⟨areaIndex (2,4,8),true,(29709/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[211, 225, 241, 13, 247, 18, 222],⟨areaIndex (3,4,7),true,(153343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[212, 226, 242, 14, 246, 31, 15],⟨areaIndex (3,7,8),true,(138439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[210, 220, 27, 236, 242, 20, 25],⟨areaIndex (2,3,8),true,(338743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[211, 221, 28, 237, 242, 230, 15],⟨areaIndex (2,7,8),true,(99497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 3, 231, 233, 189, 241, 24],⟨areaIndex (1,5,7),true,(10427/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 4, 232, 234, 189, 229],⟨areaIndex (3,5,7),false,(1273/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[211, 15, 231, 233, 260, 28, 27],⟨areaIndex (0,1,7),true,(170273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 7, 5, 228, 244, 2],⟨areaIndex (1,5,8),true,(72411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[11, 223, 18, 226, 30, 259, 29],⟨areaIndex (0,1,8),true,(34141/200000)⟩⟩, .regular ⟨.polynomial 20,[5, 9],⟨areaIndex (2,3,5),true,(706167/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 254, 244],⟨areaIndex (0,1,4),true,(71341/200000)⟩⟩, .regular ⟨.polynomial 22,[4, 252, 243],⟨areaIndex (0,1,9),true,(356273/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(356273/1000000)⟩, ⟨areaIndex (0,1,4),true,(71341/200000)⟩, ⟨areaIndex (2,3,5),true,(706167/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(34141/200000)⟩, ⟨areaIndex (1,5,8),true,(72411/500000)⟩, ⟨areaIndex (0,1,7),true,(170273/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(1273/2000)⟩, ⟨areaIndex (1,5,7),true,(10427/31250)⟩, ⟨areaIndex (2,7,8),true,(99497/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(338743/1000000)⟩, ⟨areaIndex (3,7,8),true,(138439/1000000)⟩, ⟨areaIndex (3,4,7),true,(153343/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 23,[246, 4, 230],⟨areaIndex (1,4,5),true,(165411/500000)⟩⟩, .regular ⟨.polynomial 0,[8, 245, 167],⟨areaIndex (1,5,9),true,(553663/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[243, 241, 13],⟨areaIndex (2,3,4),true,(339343/1000000)⟩⟩, .regular ⟨.polynomial 26,[266, 250, 3, 252, 222],⟨areaIndex (0,1,3),true,(256253/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[256, 240, 253, 1, 200],⟨areaIndex (1,3,4),true,(1289/5000)⟩⟩, .regular ⟨.polynomial 29,[7, 17, 29, 238, 11],⟨areaIndex (2,5,8),true,(132613/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[239, 25, 233, 3, 23, 29, 20],⟨areaIndex (3,8,9),true,(150729/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 246, 266, 258, 8, 248, 23],⟨areaIndex (0,2,7),true,(128913/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[244, 259, 7, 249, 257, 247, 24],⟨areaIndex (2,5,7),true,(149791/1000000)⟩⟩, .regular ⟨.polynomial 31,[261, 239, 11, 255, 206, 244, 230],⟨areaIndex (2,4,8),true,(118841/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[27, 256, 8, 245, 257, 240, 231],⟨areaIndex (4,8,9),true,(4397/40000)⟩⟩, .regular ⟨.polynomial 34,[6, 264, 270, 255, 12, 242, 211],⟨areaIndex (4,7,9),true,(461/4000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(461/4000)⟩, ⟨areaIndex (4,8,9),true,(4397/40000)⟩, ⟨areaIndex (2,4,8),true,(118841/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(149791/1000000)⟩, ⟨areaIndex (0,2,7),true,(128913/1000000)⟩, ⟨areaIndex (3,8,9),true,(150729/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(132613/1000000)⟩, ⟨areaIndex (1,3,4),true,(1289/5000)⟩, ⟨areaIndex (0,1,3),true,(256253/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(339343/1000000)⟩, ⟨areaIndex (1,5,9),true,(553663/1000000)⟩, ⟨areaIndex (1,4,5),true,(165411/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 36,[2, 6, 242],⟨areaIndex (2,4,5),true,(172227/500000)⟩⟩, .regular ⟨.polynomial 37,[252, 250, 1],⟨areaIndex (2,4,9),true,(241/800)⟩⟩,
   .regular ⟨.polynomial 14,[5, 251, 180],⟨areaIndex (2,5,9),true,(36979/100000)⟩⟩, .regular ⟨.polynomial 41,[248, 8, 242],⟨areaIndex (3,5,9),true,(336729/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[17],⟨areaIndex (1,3,4),false,(128659/200000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (4,5,9),false,(63021/100000)⟩⟩,
   .regular ⟨.polynomial 38,[15],⟨areaIndex (2,4,5),false,(660657/1000000)⟩⟩, .regular ⟨.polynomial 38,[6],⟨areaIndex (2,3,4),false,(327773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[245, 264, 273, 25, 274, 24, 247],⟨areaIndex (5,7,8),true,(3993/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[244, 258, 274, 13, 278, 30, 14],⟨areaIndex (3,7,8),true,(34617/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[242, 252, 26, 268, 274, 19, 24],⟨areaIndex (2,3,8),true,(5293/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[243, 253, 27, 269, 274, 262, 14],⟨areaIndex (2,7,8),true,(99511/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(99511/1000000)⟩, ⟨areaIndex (2,3,8),true,(5293/15625)⟩, ⟨areaIndex (3,7,8),true,(34617/250000)⟩,
   ⟨areaIndex (5,7,8),true,(3993/40000)⟩, ⟨areaIndex (2,3,4),false,(327773/500000)⟩, ⟨areaIndex (2,4,5),false,(660657/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(63021/100000)⟩, ⟨areaIndex (1,3,4),false,(128659/200000)⟩, ⟨areaIndex (3,5,9),true,(336729/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(36979/100000)⟩, ⟨areaIndex (2,4,9),true,(241/800)⟩, ⟨areaIndex (2,4,5),true,(172227/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[4, 35, 263, 265, 221, 273, 23],⟨areaIndex (1,5,7),true,(333677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 36, 264, 266, 221, 261],⟨areaIndex (3,5,7),false,(636461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[243, 14, 263, 265, 292, 27, 26],⟨areaIndex (0,1,7),true,(85159/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 6, 5, 260, 276, 2],⟨areaIndex (1,5,8),true,(72419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[10, 255, 17, 258, 29, 291, 28],⟨areaIndex (0,1,8),true,(85383/500000)⟩⟩, .regular ⟨.polynomial 20,[5, 8],⟨areaIndex (2,3,5),true,(353093/500000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 286, 276],⟨areaIndex (0,1,4),true,(178383/500000)⟩⟩, .regular ⟨.polynomial 22,[4, 284, 275],⟨areaIndex (0,1,9),true,(178159/500000)⟩⟩,
   .regular ⟨.polynomial 23,[278, 4, 262],⟨areaIndex (1,4,5),true,(165419/500000)⟩⟩, .regular ⟨.polynomial 0,[8, 277, 199],⟨areaIndex (1,5,9),true,(138419/250000)⟩⟩,
   .regular ⟨.polynomial 26,[297, 281, 2, 283, 253],⟨areaIndex (0,1,3),true,(128141/500000)⟩⟩, .regular ⟨.polynomial 29,[5, 14, 26, 268, 9],⟨areaIndex (2,5,8),true,(16581/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(16581/125000)⟩, ⟨areaIndex (0,1,3),true,(128141/500000)⟩, ⟨areaIndex (1,5,9),true,(138419/250000)⟩,
   ⟨areaIndex (1,4,5),true,(165419/500000)⟩, ⟨areaIndex (0,1,9),true,(178159/500000)⟩, ⟨areaIndex (0,1,4),true,(178383/500000)⟩,
   ⟨areaIndex (2,3,5),true,(353093/500000)⟩, ⟨areaIndex (0,1,8),true,(85383/500000)⟩, ⟨areaIndex (1,5,8),true,(72419/500000)⟩,
   ⟨areaIndex (0,1,7),true,(85159/500000)⟩, ⟨areaIndex (3,5,7),false,(636461/1000000)⟩, ⟨areaIndex (1,5,7),true,(333677/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 40,[269, 22, 263, 33, 20, 26, 17],⟨areaIndex (3,8,9),true,(150747/1000000)⟩⟩, .regular ⟨.polynomial 30,[2, 276, 296, 288, 6, 278, 20],⟨areaIndex (0,2,7),true,(128961/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[274, 289, 5, 279, 287, 277, 21],⟨areaIndex (2,5,7),true,(74917/500000)⟩⟩, .regular ⟨.polynomial 31,[291, 269, 9, 285, 236, 274, 260],⟨areaIndex (2,4,8),true,(59421/500000)⟩⟩,
   .regular ⟨.polynomial 32,[24, 286, 6, 275, 287, 270, 261],⟨areaIndex (4,8,9),true,(27483/250000)⟩⟩, .regular ⟨.polynomial 34,[36, 294, 300, 285, 10, 272, 241],⟨areaIndex (4,7,9),true,(57629/500000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 6, 272],⟨areaIndex (2,4,5),true,(34449/100000)⟩⟩, .regular ⟨.polynomial 14,[4, 280, 209],⟨areaIndex (2,5,9),true,(369833/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[277, 7, 271],⟨areaIndex (3,5,9),true,(336747/1000000)⟩⟩, .regular ⟨.polynomial 16,[14],⟨areaIndex (1,3,4),false,(321617/500000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (4,5,9),false,(630167/1000000)⟩⟩, .regular ⟨.polynomial 38,[4],⟨areaIndex (2,3,4),false,(65551/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(65551/100000)⟩, ⟨areaIndex (4,5,9),false,(630167/1000000)⟩, ⟨areaIndex (1,3,4),false,(321617/500000)⟩,
   ⟨areaIndex (3,5,9),true,(336747/1000000)⟩, ⟨areaIndex (2,5,9),true,(369833/1000000)⟩, ⟨areaIndex (2,4,5),true,(34449/100000)⟩,
   ⟨areaIndex (4,7,9),true,(57629/500000)⟩, ⟨areaIndex (4,8,9),true,(27483/250000)⟩, ⟨areaIndex (2,4,8),true,(59421/500000)⟩,
   ⟨areaIndex (2,5,7),true,(74917/500000)⟩, ⟨areaIndex (0,2,7),true,(128961/1000000)⟩, ⟨areaIndex (3,8,9),true,(150747/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[273, 292, 301, 21, 302, 20, 275],⟨areaIndex (5,7,8),true,(99827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[272, 286, 302, 11, 306, 26, 12],⟨areaIndex (3,7,8),true,(138477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[2, 61, 289, 291, 247, 299, 17],⟨areaIndex (1,5,7),true,(166841/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[3, 62, 290, 292, 247, 287],⟨areaIndex (3,5,7),false,(318223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[269, 10, 289, 291, 318, 21, 20],⟨areaIndex (0,1,7),true,(85167/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 4, 3, 286, 302, 2],⟨areaIndex (1,5,8),true,(36211/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[7, 281, 13, 284, 23, 317, 22],⟨areaIndex (0,1,8),true,(170787/1000000)⟩⟩, .regular ⟨.polynomial 21,[0, 311, 301],⟨areaIndex (0,1,4),true,(356787/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 309, 300],⟨areaIndex (0,1,9),true,(178167/500000)⟩⟩, .regular ⟨.polynomial 23,[303, 3, 287],⟨areaIndex (1,4,5),true,(82711/250000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 302, 224],⟨areaIndex (1,5,9),true,(553681/1000000)⟩⟩, .regular ⟨.polynomial 42,[295, 310, 1, 300, 308, 298, 13],⟨areaIndex (2,5,7),true,(149849/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(149849/1000000)⟩, ⟨areaIndex (1,5,9),true,(553681/1000000)⟩, ⟨areaIndex (1,4,5),true,(82711/250000)⟩,
   ⟨areaIndex (0,1,9),true,(178167/500000)⟩, ⟨areaIndex (0,1,4),true,(356787/1000000)⟩, ⟨areaIndex (0,1,8),true,(170787/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(36211/250000)⟩, ⟨areaIndex (0,1,7),true,(85167/500000)⟩, ⟨areaIndex (3,5,7),false,(318223/500000)⟩,
   ⟨areaIndex (1,5,7),true,(166841/500000)⟩, ⟨areaIndex (3,7,8),true,(138477/1000000)⟩, ⟨areaIndex (5,7,8),true,(99827/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 32,[15, 306, 1, 295, 307, 290, 281],⟨areaIndex (4,8,9),true,(54967/500000)⟩⟩, .regular ⟨.polynomial 34,[56, 314, 320, 305, 5, 292, 261],⟨areaIndex (4,7,9),true,(115261/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 299, 228],⟨areaIndex (2,5,9),true,(46231/125000)⟩⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (4,5,9),false,(78769/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[289, 308, 317, 11, 318, 10, 291],⟨areaIndex (5,7,8),true,(24957/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[282, 3, 302, 304, 331, 9, 8],⟨areaIndex (0,1,7),true,(170339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[2, 293, 5, 296, 10, 329, 9],⟨areaIndex (0,1,8),true,(85397/500000)⟩⟩, .regular ⟨.polynomial 21,[0, 323, 313],⟨areaIndex (0,1,4),true,(178397/500000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 321, 312],⟨areaIndex (0,1,9),true,(356339/1000000)⟩⟩, .regular ⟨.polynomial 16,[1],⟨areaIndex (1,3,4),false,(321603/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(321603/500000)⟩, ⟨areaIndex (0,1,9),true,(356339/1000000)⟩, ⟨areaIndex (0,1,4),true,(178397/500000)⟩,
   ⟨areaIndex (0,1,8),true,(85397/500000)⟩, ⟨areaIndex (0,1,7),true,(170339/1000000)⟩, ⟨areaIndex (5,7,8),true,(24957/250000)⟩,
   ⟨areaIndex (4,5,9),false,(78769/125000)⟩, ⟨areaIndex (2,5,9),true,(46231/125000)⟩, ⟨areaIndex (4,7,9),true,(115261/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(54967/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(356339/1000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),false,(321603/500000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(339343/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(24957/250000)⟩,
   ⟨areaIndex (7,8,9),true,(96917/1000000)⟩]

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
  have hsub : exported.all (state23.contains) = true := by decide +kernel
  intro e he
  exact hb24 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppppmmStage1
