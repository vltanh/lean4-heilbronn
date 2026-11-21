module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rpmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((61707/500000),(110567/250000)), ((106093/1000000),(65509/125000)), ((96859/250000),(107397/125000)), ((8323/20000),(78163/100000)), ((96859/250000),(809809/1000000)), ((340573/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((120109/250000),(907/1000)), ((89213/250000),(28299/40000)), ((175251/1000000),(617801/1000000)), ((305193/500000),(907/1000)), ((71/100),(1)), ((123439/1000000),(602831/1000000))]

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
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) false, Bracket.fact (5,7,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (0,3,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(133362536441/250000000000)⟩, ⟨areaIndex (2,4,9),false,(153141/250000)⟩, ⟨areaIndex (2,4,5),false,(412774932709/500000000000)⟩,
   ⟨areaIndex (2,3,4),false,(153141/250000)⟩, ⟨areaIndex (1,5,9),false,(957863149283/1000000000000)⟩, ⟨areaIndex (0,5,9),false,(438293/500000)⟩,
   ⟨areaIndex (0,4,9),false,(8765763141/10000000000)⟩, ⟨areaIndex (0,4,5),false,(354933616037/500000000000)⟩, ⟨areaIndex (0,3,5),false,(438293/500000)⟩,
   ⟨areaIndex (0,3,4),false,(5962261993/7812500000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(96859/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(14170868647/31250000000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(14345698851/125000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(141456799071/500000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(8693380727/62500000000)⟩,
   ⟨areaIndex (0,2,4),true,(96859/250000)⟩, ⟨areaIndex (0,2,3),true,(1850238007/7812500000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (133362536441/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (153141/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (412774932709/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (153141/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (957863149283/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (438293/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (8765763141/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (354933616037/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (438293/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (5962261993/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (96859/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (14170868647/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (14345698851/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (141456799071/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (8693380727/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (96859/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (1850238007/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 3 2 4 5 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 4 0 3 7 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 0 5 7 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 0 7 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 4 3 5 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 9 0 3 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,3,4,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,5,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,5,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def terms17 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def relation20 : Relation := .fan (0,4,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,3,4) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,4,9) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 4 7 0 2 3 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 8 0 2 3 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 9 2 3 4 5

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (0,3,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,5,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (3,4,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨4,0,3,5,8⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 3 7 0 2 4 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (3,4,5,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 5 0 3 7 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,5,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 5 7 0 3 4 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 4 8 0 2 3 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 5 8 0 2 3 4

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (2,3,4,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (2,4,7,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[38, 34, 18],⟨areaIndex (0,3,5),true,(60153/200000)⟩⟩, .regular ⟨.polynomial 1,[35, 34, 12],⟨areaIndex (0,5,9),true,(60153/200000)⟩⟩,
   .regular ⟨.polynomial 2,[31, 21, 29, 24, 5],⟨areaIndex (3,5,9),true,(111203/1000000)⟩⟩, .regular ⟨.polynomial 3,[45, 17, 39, 28, 5],⟨areaIndex (0,4,7),true,(81183/500000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 17, 39, 30, 11],⟨areaIndex (2,4,8),true,(25379/250000)⟩⟩, .regular ⟨.polynomial 5,[4, 18, 41, 22, 5],⟨areaIndex (0,5,8),true,(50537/500000)⟩⟩,
   .regular ⟨.polynomial 6,[32, 44, 20, 49, 31, 5, 15],⟨areaIndex (2,5,7),true,(42611/250000)⟩⟩, .regular ⟨.polynomial 7,[45, 31, 22, 49, 44, 32, 10],⟨areaIndex (0,7,9),true,(57649/500000)⟩⟩,
   .regular ⟨.polynomial 8,[19, 50, 0, 34, 6, 33, 9],⟨areaIndex (0,5,7),true,(177407/1000000)⟩⟩, .regular ⟨.polynomial 9,[19, 51, 41, 34, 1, 4, 10],⟨areaIndex (0,7,8),true,(60143/500000)⟩⟩,
   .regular ⟨.polynomial 10,[21, 40, 25, 36, 7, 35, 11],⟨areaIndex (3,5,7),true,(118061/1000000)⟩⟩, .regular ⟨.polynomial 11,[50, 22, 33, 3, 47, 26, 19],⟨areaIndex (4,7,9),true,(12039/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(12039/125000)⟩, ⟨areaIndex (3,5,7),true,(118061/1000000)⟩, ⟨areaIndex (0,7,8),true,(60143/500000)⟩,
   ⟨areaIndex (0,5,7),true,(177407/1000000)⟩, ⟨areaIndex (0,7,9),true,(57649/500000)⟩, ⟨areaIndex (2,5,7),true,(42611/250000)⟩,
   ⟨areaIndex (0,5,8),true,(50537/500000)⟩, ⟨areaIndex (2,4,8),true,(25379/250000)⟩, ⟨areaIndex (0,4,7),true,(81183/500000)⟩,
   ⟨areaIndex (3,5,9),true,(111203/1000000)⟩, ⟨areaIndex (0,5,9),true,(60153/200000)⟩, ⟨areaIndex (0,3,5),true,(60153/200000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[50, 8, 33],⟨areaIndex (0,3,4),true,(174183/500000)⟩⟩, .regular ⟨.polynomial 13,[51, 4, 2],⟨areaIndex (0,3,5),true,(97117/250000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 4, 30],⟨areaIndex (0,3,8),true,(153143/500000)⟩⟩, .regular ⟨.polynomial 15,[50, 9, 28],⟨areaIndex (0,4,5),true,(143537/500000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 39, 27],⟨areaIndex (2,5,9),true,(89111/250000)⟩⟩, .support 17 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [31, 17] ⟨areaIndex (3,5,7),true,(133513/1000000)⟩,
   .regular ⟨.polynomial 18,[2],⟨areaIndex (0,2,5),true,(143537/500000)⟩⟩, .regular ⟨.polynomial 19,[41],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[28, 2, 11, 58, 60, 47, 3],⟨areaIndex (2,7,9),true,(120949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[28, 34, 15, 56, 62, 46, 14],⟨areaIndex (2,7,8),true,(1706/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[29, 35, 16, 57, 59, 41, 19],⟨areaIndex (3,8,9),true,(11923/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[28, 34, 15, 14, 10, 45, 42],⟨areaIndex (3,4,7),true,(144557/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(144557/1000000)⟩, ⟨areaIndex (3,8,9),true,(11923/125000)⟩, ⟨areaIndex (2,7,8),true,(1706/15625)⟩,
   ⟨areaIndex (2,7,9),true,(120949/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(143537/500000)⟩,
   ⟨areaIndex (3,5,7),true,(133513/1000000)⟩, ⟨areaIndex (2,5,9),true,(89111/250000)⟩, ⟨areaIndex (0,4,5),true,(143537/500000)⟩,
   ⟨areaIndex (0,3,8),true,(153143/500000)⟩, ⟨areaIndex (0,3,5),true,(97117/250000)⟩, ⟨areaIndex (0,3,4),true,(174183/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[29, 35, 16, 15, 9, 41, 1],⟨areaIndex (3,7,8),true,(11611/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[28, 1, 50, 53, 6, 11, 9],⟨areaIndex (0,5,7),true,(302467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[26, 39, 43, 46, 69, 68, 7],⟨areaIndex (0,2,8),true,(54369/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[27, 40, 44, 47, 13, 11],⟨areaIndex (0,5,8),true,(117771/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[66, 2, 10],⟨areaIndex (0,3,5),true,(26449/50000)⟩⟩, .regular ⟨.polynomial 20,[64, 1, 42],⟨areaIndex (0,4,5),true,(303771/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[58, 55, 6],⟨areaIndex (2,3,4),true,(330557/1000000)⟩⟩, .regular ⟨.polynomial 22,[56, 10, 19],⟨areaIndex (2,4,9),true,(310261/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[75, 29, 3, 59, 12],⟨areaIndex (0,3,9),true,(104759/1000000)⟩⟩, .regular ⟨.polynomial 5,[4, 46, 3, 50, 33],⟨areaIndex (0,5,8),true,(145179/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[60, 72, 48, 77, 59, 5, 43],⟨areaIndex (2,5,7),true,(39651/200000)⟩⟩, .regular ⟨.polynomial 7,[73, 3, 50, 77, 2, 60, 38],⟨areaIndex (0,7,9),true,(121829/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(121829/1000000)⟩, ⟨areaIndex (2,5,7),true,(39651/200000)⟩, ⟨areaIndex (0,5,8),true,(145179/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(104759/1000000)⟩, ⟨areaIndex (2,4,9),true,(310261/1000000)⟩, ⟨areaIndex (2,3,4),true,(330557/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(303771/1000000)⟩, ⟨areaIndex (0,3,5),true,(26449/50000)⟩, ⟨areaIndex (0,5,8),true,(117771/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(54369/200000)⟩, ⟨areaIndex (0,5,7),true,(302467/1000000)⟩, ⟨areaIndex (3,7,8),true,(11611/100000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 24,[79, 50, 7, 61, 17, 12, 16],⟨areaIndex (0,4,7),true,(217433/1000000)⟩⟩, .regular ⟨.polynomial 25,[80, 49, 8, 15, 18, 12, 17],⟨areaIndex (0,7,8),true,(39221/250000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 49, 60, 17, 64, 53, 18],⟨areaIndex (4,7,9),true,(69707/500000)⟩⟩, .regular ⟨.polynomial 12,[77, 2, 15],⟨areaIndex (0,3,4),true,(45499/100000)⟩⟩,
   .regular ⟨.polynomial 14,[78, 2, 15],⟨areaIndex (0,3,8),true,(182997/500000)⟩⟩, .regular ⟨.polynomial 15,[76, 7, 54],⟨areaIndex (0,4,5),true,(331179/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 21, 53],⟨areaIndex (2,5,9),true,(103051/250000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (0,2,5),true,(331179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[52, 26, 18, 82, 84, 71, 1],⟨areaIndex (2,7,9),true,(25373/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[52, 58, 11, 80, 5, 67],⟨areaIndex (3,4,8),true,(601/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[53, 59, 12, 81, 13, 65, 43],⟨areaIndex (3,8,9),true,(3877/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[52, 58, 11, 21, 7, 69, 66],⟨areaIndex (3,4,7),true,(31451/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(31451/200000)⟩, ⟨areaIndex (3,8,9),true,(3877/40000)⟩, ⟨areaIndex (3,4,8),true,(601/6250)⟩,
   ⟨areaIndex (2,7,9),true,(25373/200000)⟩, ⟨areaIndex (0,2,5),true,(331179/1000000)⟩, ⟨areaIndex (2,5,9),true,(103051/250000)⟩,
   ⟨areaIndex (0,4,5),true,(331179/1000000)⟩, ⟨areaIndex (0,3,8),true,(182997/500000)⟩, ⟨areaIndex (0,3,4),true,(45499/100000)⟩,
   ⟨areaIndex (4,7,9),true,(69707/500000)⟩, ⟨areaIndex (0,7,8),true,(39221/250000)⟩, ⟨areaIndex (0,4,7),true,(217433/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[53, 59, 12, 22, 7, 65, 1],⟨areaIndex (3,7,8),true,(123317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[52, 1, 74, 77, 5, 20, 7],⟨areaIndex (0,5,7),true,(361209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[53, 2, 75, 78, 23, 9, 85],⟨areaIndex (0,7,8),true,(90179/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[51, 64, 68, 5, 22, 9],⟨areaIndex (0,5,8),true,(149957/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[90, 15, 4],⟨areaIndex (0,3,4),true,(58461/125000)⟩⟩, .regular ⟨.polynomial 0,[91, 3, 35],⟨areaIndex (0,3,5),true,(293861/500000)⟩⟩,
   .regular ⟨.polynomial 28,[92, 3, 5],⟨areaIndex (0,3,8),true,(15867/40000)⟩⟩, .regular ⟨.polynomial 20,[90, 3, 68],⟨areaIndex (0,4,5),true,(335957/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 20, 67],⟨areaIndex (0,5,9),true,(288019/500000)⟩⟩, .regular ⟨.polynomial 21,[85, 82, 9],⟨areaIndex (2,3,4),true,(68651/200000)⟩⟩,
   .regular ⟨.polynomial 22,[83, 13, 19],⟨areaIndex (2,4,9),true,(359279/1000000)⟩⟩, .regular ⟨.polynomial 29,[24, 14, 70],⟨areaIndex (2,5,9),true,(10453/25000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(10453/25000)⟩, ⟨areaIndex (2,4,9),true,(359279/1000000)⟩, ⟨areaIndex (2,3,4),true,(68651/200000)⟩,
   ⟨areaIndex (0,5,9),true,(288019/500000)⟩, ⟨areaIndex (0,4,5),true,(335957/1000000)⟩, ⟨areaIndex (0,3,8),true,(15867/40000)⟩,
   ⟨areaIndex (0,3,5),true,(293861/500000)⟩, ⟨areaIndex (0,3,4),true,(58461/125000)⟩, ⟨areaIndex (0,5,8),true,(149957/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(90179/500000)⟩, ⟨areaIndex (0,5,7),true,(361209/1000000)⟩, ⟨areaIndex (3,7,8),true,(123317/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 30,[14, 77, 73],⟨areaIndex (3,4,5),true,(3527/12500)⟩⟩, .regular ⟨.polynomial 23,[104, 58, 7, 88, 41],⟨areaIndex (0,3,9),true,(7021/62500)⟩⟩,
   .regular ⟨.polynomial 31,[8, 81, 0, 1, 71],⟨areaIndex (3,5,9),true,(1768/15625)⟩⟩, .regular ⟨.polynomial 32,[10, 76, 98, 2, 70],⟨areaIndex (3,4,8),true,(98237/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[10, 77, 8, 81, 64],⟨areaIndex (0,5,8),true,(161031/1000000)⟩⟩, .regular ⟨.polynomial 33,[109, 5, 8, 96, 69],⟨areaIndex (0,2,9),true,(96523/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[92, 104, 80, 109, 91, 12, 75],⟨areaIndex (2,5,7),true,(205413/1000000)⟩⟩, .regular ⟨.polynomial 7,[105, 8, 82, 109, 5, 92, 70],⟨areaIndex (0,7,9),true,(130421/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[110, 83, 9, 106, 2, 20, 74],⟨areaIndex (2,3,7),true,(48269/500000)⟩⟩, .regular ⟨.polynomial 24,[112, 83, 15, 94, 25, 21, 49],⟨areaIndex (0,4,7),true,(47937/200000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 81, 9, 25, 96, 85, 50],⟨areaIndex (4,7,9),true,(71949/500000)⟩⟩, .regular ⟨.polynomial 12,[109, 1, 23],⟨areaIndex (0,3,4),true,(24497/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(24497/50000)⟩, ⟨areaIndex (4,7,9),true,(71949/500000)⟩, ⟨areaIndex (0,4,7),true,(47937/200000)⟩,
   ⟨areaIndex (2,3,7),true,(48269/500000)⟩, ⟨areaIndex (0,7,9),true,(130421/1000000)⟩, ⟨areaIndex (2,5,7),true,(205413/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(96523/1000000)⟩, ⟨areaIndex (0,5,8),true,(161031/1000000)⟩, ⟨areaIndex (3,4,8),true,(98237/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(1768/15625)⟩, ⟨areaIndex (0,3,9),true,(7021/62500)⟩, ⟨areaIndex (3,4,5),true,(3527/12500)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[107, 7, 85],⟨areaIndex (0,4,5),true,(347031/1000000)⟩⟩, .regular ⟨.polynomial 16,[6, 28, 84],⟨areaIndex (2,5,9),true,(212639/500000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 91, 87],⟨areaIndex (3,4,5),true,(284237/1000000)⟩⟩, .regular ⟨.polynomial 18,[2],⟨areaIndex (0,2,5),true,(347031/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(715763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[85, 59, 27, 115, 11, 104, 3],⟨areaIndex (2,7,9),true,(128789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[85, 91, 13, 113, 119, 103, 11],⟨areaIndex (2,7,8),true,(56883/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[86, 92, 14, 114, 7, 4],⟨areaIndex (3,4,8),true,(4057/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[87, 93, 15, 115, 18, 99, 17],⟨areaIndex (3,8,9),true,(98173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[86, 92, 13, 31, 9, 6, 100],⟨areaIndex (3,4,7),true,(32713/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[87, 93, 14, 32, 27, 99, 1],⟨areaIndex (3,7,8),true,(127349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[86, 1, 108, 14, 7, 29, 10],⟨areaIndex (0,5,7),true,(95893/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(95893/250000)⟩, ⟨areaIndex (3,7,8),true,(127349/1000000)⟩, ⟨areaIndex (3,4,7),true,(32713/200000)⟩,
   ⟨areaIndex (3,8,9),true,(98173/1000000)⟩, ⟨areaIndex (3,4,8),true,(4057/40000)⟩, ⟨areaIndex (2,7,8),true,(56883/500000)⟩,
   ⟨areaIndex (2,7,9),true,(128789/1000000)⟩, ⟨areaIndex (2,3,5),false,(715763/1000000)⟩, ⟨areaIndex (0,2,5),true,(347031/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(284237/1000000)⟩, ⟨areaIndex (2,5,9),true,(212639/500000)⟩, ⟨areaIndex (0,4,5),true,(347031/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[84, 97, 101, 4, 30, 11],⟨areaIndex (0,5,8),true,(162961/1000000)⟩⟩, .regular ⟨.polynomial 27,[123, 15, 3],⟨areaIndex (0,3,4),true,(397/800)⟩⟩,
   .regular ⟨.polynomial 0,[124, 2, 68],⟨areaIndex (0,3,5),true,(122017/200000)⟩⟩, .regular ⟨.polynomial 20,[122, 2, 100],⟨areaIndex (0,4,5),true,(348961/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 20, 99],⟨areaIndex (0,5,9),true,(606993/1000000)⟩⟩, .regular ⟨.polynomial 21,[20, 114, 7],⟨areaIndex (2,3,4),true,(353103/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[115, 12, 19],⟨areaIndex (2,4,9),true,(365687/1000000)⟩⟩, .regular ⟨.polynomial 29,[24, 13, 102],⟨areaIndex (2,5,9),true,(213601/500000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 109, 105],⟨areaIndex (3,4,5),true,(11497/40000)⟩⟩, .regular ⟨.polynomial 23,[136, 30, 6, 120, 16],⟨areaIndex (0,3,9),true,(29177/250000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 113, 0, 1, 103],⟨areaIndex (3,5,9),true,(118299/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 108, 130, 2, 102],⟨areaIndex (3,4,8),true,(102669/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(102669/1000000)⟩, ⟨areaIndex (3,5,9),true,(118299/1000000)⟩, ⟨areaIndex (0,3,9),true,(29177/250000)⟩,
   ⟨areaIndex (3,4,5),true,(11497/40000)⟩, ⟨areaIndex (2,5,9),true,(213601/500000)⟩, ⟨areaIndex (2,4,9),true,(365687/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(353103/1000000)⟩, ⟨areaIndex (0,5,9),true,(606993/1000000)⟩, ⟨areaIndex (0,4,5),true,(348961/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(122017/200000)⟩, ⟨areaIndex (0,3,4),true,(397/800)⟩, ⟨areaIndex (0,5,8),true,(162961/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 5,[9, 109, 8, 113, 96],⟨areaIndex (0,5,8),true,(167197/1000000)⟩⟩, .regular ⟨.polynomial 33,[141, 5, 8, 128, 101],⟨areaIndex (0,2,9),true,(100411/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[124, 136, 112, 141, 123, 11, 107],⟨areaIndex (2,5,7),true,(104069/500000)⟩⟩, .regular ⟨.polynomial 36,[137, 7, 114, 23, 5, 0, 22],⟨areaIndex (0,7,9),true,(67267/500000)⟩⟩,
   .regular ⟨.polynomial 34,[142, 115, 9, 138, 2, 18, 106],⟨areaIndex (2,3,7),true,(49319/500000)⟩⟩, .regular ⟨.polynomial 24,[144, 115, 14, 126, 25, 19, 24],⟨areaIndex (0,4,7),true,(250887/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[145, 114, 15, 23, 26, 19, 25],⟨areaIndex (0,7,8),true,(47371/250000)⟩⟩, .regular ⟨.polynomial 26,[13, 114, 10, 25, 129, 118, 26],⟨areaIndex (4,7,9),true,(4623/31250)⟩⟩,
   .regular ⟨.polynomial 12,[142, 2, 22],⟨areaIndex (0,3,4),true,(126863/250000)⟩⟩, .regular ⟨.polynomial 14,[143, 2, 22],⟨areaIndex (0,3,8),true,(409833/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[141, 9, 119],⟨areaIndex (0,4,5),true,(353197/1000000)⟩⟩, .regular ⟨.polynomial 37,[23, 7, 118],⟨areaIndex (0,5,9),true,(305553/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(305553/500000)⟩, ⟨areaIndex (0,4,5),true,(353197/1000000)⟩, ⟨areaIndex (0,3,8),true,(409833/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(126863/250000)⟩, ⟨areaIndex (4,7,9),true,(4623/31250)⟩, ⟨areaIndex (0,7,8),true,(47371/250000)⟩,
   ⟨areaIndex (0,4,7),true,(250887/1000000)⟩, ⟨areaIndex (2,3,7),true,(49319/500000)⟩, ⟨areaIndex (0,7,9),true,(67267/500000)⟩,
   ⟨areaIndex (2,5,7),true,(104069/500000)⟩, ⟨areaIndex (0,2,9),true,(100411/1000000)⟩, ⟨areaIndex (0,5,8),true,(167197/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 16,[9, 30, 119],⟨areaIndex (2,5,9),true,(429927/1000000)⟩⟩, .regular ⟨.polynomial 35,[13, 126, 122],⟨areaIndex (3,4,5),true,(288669/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (0,2,5),true,(353197/1000000)⟩⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(711331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[120, 94, 28, 150, 155, 1],⟨areaIndex (0,2,7),true,(70551/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[121, 95, 29, 151, 15, 140, 4],⟨areaIndex (2,7,9),true,(64937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[121, 127, 17, 149, 1, 139, 15],⟨areaIndex (2,7,8),true,(57193/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[122, 128, 18, 150, 10, 5],⟨areaIndex (3,4,8),true,(1043/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[123, 129, 19, 151, 22, 135, 21],⟨areaIndex (3,8,9),true,(4971/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[122, 128, 17, 33, 12, 7, 136],⟨areaIndex (3,4,7),true,(167/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[123, 129, 18, 34, 12, 135, 1],⟨areaIndex (3,7,8),true,(129423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[120, 15, 5, 144, 8, 12, 11],⟨areaIndex (0,5,7),true,(12261/31250)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(12261/31250)⟩, ⟨areaIndex (3,7,8),true,(129423/1000000)⟩, ⟨areaIndex (3,4,7),true,(167/1000)⟩,
   ⟨areaIndex (3,8,9),true,(4971/50000)⟩, ⟨areaIndex (3,4,8),true,(1043/10000)⟩, ⟨areaIndex (2,7,8),true,(57193/500000)⟩,
   ⟨areaIndex (2,7,9),true,(64937/500000)⟩, ⟨areaIndex (0,2,7),true,(70551/500000)⟩, ⟨areaIndex (2,3,5),false,(711331/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(353197/1000000)⟩, ⟨areaIndex (3,4,5),true,(288669/1000000)⟩, ⟨areaIndex (2,5,9),true,(429927/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[120, 133, 137, 4, 33, 13],⟨areaIndex (0,5,8),true,(33587/200000)⟩⟩, .regular ⟨.polynomial 27,[159, 19, 3],⟨areaIndex (0,3,4),true,(510887/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[160, 2, 104],⟨areaIndex (0,3,5),true,(123773/200000)⟩⟩, .regular ⟨.polynomial 20,[158, 2, 136],⟨areaIndex (0,4,5),true,(70787/200000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 24, 135],⟨areaIndex (0,5,9),true,(309943/500000)⟩⟩, .regular ⟨.polynomial 21,[24, 150, 7],⟨areaIndex (2,3,4),true,(179319/500000)⟩⟩,
   .regular ⟨.polynomial 22,[151, 12, 22],⟨areaIndex (2,4,9),true,(37081/100000)⟩⟩, .regular ⟨.polynomial 29,[28, 13, 138],⟨areaIndex (2,5,9),true,(107753/250000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 145, 141],⟨areaIndex (3,4,5),true,(2903/10000)⟩⟩, .regular ⟨.polynomial 23,[172, 34, 6, 156, 17],⟨areaIndex (0,3,9),true,(120297/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 149, 0, 1, 139],⟨areaIndex (3,5,9),true,(60587/500000)⟩⟩, .regular ⟨.polynomial 32,[9, 144, 166, 2, 138],⟨areaIndex (3,4,8),true,(104963/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(104963/1000000)⟩, ⟨areaIndex (3,5,9),true,(60587/500000)⟩, ⟨areaIndex (0,3,9),true,(120297/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(2903/10000)⟩, ⟨areaIndex (2,5,9),true,(107753/250000)⟩, ⟨areaIndex (2,4,9),true,(37081/100000)⟩,
   ⟨areaIndex (2,3,4),true,(179319/500000)⟩, ⟨areaIndex (0,5,9),true,(309943/500000)⟩, ⟨areaIndex (0,4,5),true,(70787/200000)⟩,
   ⟨areaIndex (0,3,5),true,(123773/200000)⟩, ⟨areaIndex (0,3,4),true,(510887/1000000)⟩, ⟨areaIndex (0,5,8),true,(33587/200000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 5,[9, 145, 8, 149, 132],⟨areaIndex (0,5,8),true,(84797/500000)⟩⟩, .regular ⟨.polynomial 33,[177, 5, 8, 164, 137],⟨areaIndex (0,2,9),true,(6377/62500)⟩⟩,
   .regular ⟨.polynomial 6,[160, 172, 148, 177, 159, 11, 143],⟨areaIndex (2,5,7),true,(26151/125000)⟩⟩, .regular ⟨.polynomial 36,[173, 7, 150, 24, 5, 0, 23],⟨areaIndex (0,7,9),true,(34477/250000)⟩⟩,
   .regular ⟨.polynomial 34,[178, 151, 9, 174, 2, 18, 142],⟨areaIndex (2,3,7),true,(24971/250000)⟩⟩, .regular ⟨.polynomial 24,[180, 151, 14, 162, 26, 19, 25],⟨areaIndex (0,4,7),true,(256721/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 149, 157, 18, 8, 152, 144],⟨areaIndex (3,5,7),true,(134117/1000000)⟩⟩, .regular ⟨.polynomial 25,[182, 151, 16, 24, 28, 20, 27],⟨areaIndex (0,7,8),true,(97371/500000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 151, 11, 26, 166, 155, 28],⟨areaIndex (4,7,9),true,(9409/62500)⟩⟩, .regular ⟨.polynomial 12,[179, 3, 23],⟨areaIndex (0,3,4),true,(516721/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[180, 22, 3],⟨areaIndex (0,3,5),true,(619469/1000000)⟩⟩, .regular ⟨.polynomial 14,[181, 3, 24],⟨areaIndex (0,3,8),true,(83433/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(83433/200000)⟩, ⟨areaIndex (0,3,5),true,(619469/1000000)⟩, ⟨areaIndex (0,3,4),true,(516721/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(9409/62500)⟩, ⟨areaIndex (0,7,8),true,(97371/500000)⟩, ⟨areaIndex (3,5,7),true,(134117/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(256721/1000000)⟩, ⟨areaIndex (2,3,7),true,(24971/250000)⟩, ⟨areaIndex (0,7,9),true,(34477/250000)⟩,
   ⟨areaIndex (2,5,7),true,(26151/125000)⟩, ⟨areaIndex (0,2,9),true,(6377/62500)⟩, ⟨areaIndex (0,5,8),true,(84797/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 15,[179, 11, 157],⟨areaIndex (0,4,5),true,(177797/500000)⟩⟩, .regular ⟨.polynomial 37,[25, 9, 156],⟨areaIndex (0,5,9),true,(31163/50000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 32, 157],⟨areaIndex (2,5,9),true,(216041/500000)⟩⟩, .regular ⟨.polynomial 35,[15, 164, 160],⟨areaIndex (3,4,5),true,(290963/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (0,2,5),true,(177797/500000)⟩⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(709037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[158, 11, 30, 188, 193, 1],⟨areaIndex (0,2,7),true,(143729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[159, 12, 31, 189, 17, 178, 4],⟨areaIndex (2,7,9),true,(32589/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[159, 165, 19, 187, 1, 177, 17],⟨areaIndex (2,7,8),true,(11487/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[160, 166, 20, 188, 11, 5],⟨areaIndex (3,4,8),true,(21163/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[161, 167, 21, 189, 24, 173, 23],⟨areaIndex (3,8,9),true,(100267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[160, 166, 19, 35, 13, 7, 174],⟨areaIndex (3,4,7),true,(84549/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(84549/500000)⟩, ⟨areaIndex (3,8,9),true,(100267/1000000)⟩, ⟨areaIndex (3,4,8),true,(21163/200000)⟩,
   ⟨areaIndex (2,7,8),true,(11487/100000)⟩, ⟨areaIndex (2,7,9),true,(32589/250000)⟩, ⟨areaIndex (0,2,7),true,(143729/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(709037/1000000)⟩, ⟨areaIndex (0,2,5),true,(177797/500000)⟩, ⟨areaIndex (3,4,5),true,(290963/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(216041/500000)⟩, ⟨areaIndex (0,5,9),true,(31163/50000)⟩, ⟨areaIndex (0,4,5),true,(177797/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[161, 167, 20, 36, 12, 173, 1],⟨areaIndex (3,7,8),true,(32661/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[158, 16, 5, 182, 8, 12, 11],⟨areaIndex (0,5,7),true,(396231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[158, 171, 175, 4, 15, 13],⟨areaIndex (0,5,8),true,(169989/1000000)⟩⟩, .regular ⟨.polynomial 27,[197, 21, 3],⟨areaIndex (0,3,4),true,(518819/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[198, 2, 21],⟨areaIndex (0,3,5),true,(155837/250000)⟩⟩, .regular ⟨.polynomial 20,[196, 2, 174],⟨areaIndex (0,4,5),true,(355989/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 26, 173],⟨areaIndex (0,5,9),true,(627139/1000000)⟩⟩, .regular ⟨.polynomial 21,[26, 188, 7],⟨areaIndex (2,3,4),true,(180991/500000)⟩⟩,
   .regular ⟨.polynomial 22,[189, 12, 23],⟨areaIndex (2,4,9),true,(3739/10000)⟩⟩, .regular ⟨.polynomial 29,[30, 13, 176],⟨areaIndex (2,5,9),true,(108141/250000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 183, 179],⟨areaIndex (3,4,5),true,(58363/200000)⟩⟩, .regular ⟨.polynomial 23,[210, 36, 6, 194, 17],⟨areaIndex (0,3,9),true,(61117/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(61117/500000)⟩, ⟨areaIndex (3,4,5),true,(58363/200000)⟩, ⟨areaIndex (2,5,9),true,(108141/250000)⟩,
   ⟨areaIndex (2,4,9),true,(3739/10000)⟩, ⟨areaIndex (2,3,4),true,(180991/500000)⟩, ⟨areaIndex (0,5,9),true,(627139/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(355989/1000000)⟩, ⟨areaIndex (0,3,5),true,(155837/250000)⟩, ⟨areaIndex (0,3,4),true,(518819/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(169989/1000000)⟩, ⟨areaIndex (0,5,7),true,(396231/1000000)⟩, ⟨areaIndex (3,7,8),true,(32661/250000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 31,[7, 187, 0, 1, 177],⟨areaIndex (3,5,9),true,(1227/10000)⟩⟩, .regular ⟨.polynomial 32,[9, 182, 204, 2, 176],⟨areaIndex (3,4,8),true,(106201/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 183, 8, 187, 170],⟨areaIndex (0,5,8),true,(85367/500000)⟩⟩, .regular ⟨.polynomial 33,[215, 5, 8, 202, 175],⟨areaIndex (0,2,9),true,(102887/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[198, 210, 186, 215, 197, 11, 181],⟨areaIndex (2,5,7),true,(104877/500000)⟩⟩, .regular ⟨.polynomial 36,[211, 7, 188, 24, 5, 0, 23],⟨areaIndex (0,7,9),true,(69769/500000)⟩⟩,
   .regular ⟨.polynomial 34,[216, 189, 9, 212, 2, 18, 180],⟨areaIndex (2,3,7),true,(100621/1000000)⟩⟩, .regular ⟨.polynomial 24,[218, 189, 14, 200, 26, 19, 25],⟨areaIndex (0,4,7),true,(64939/250000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 187, 195, 18, 8, 190, 182],⟨areaIndex (3,5,7),true,(67993/500000)⟩⟩, .regular ⟨.polynomial 25,[220, 189, 16, 24, 28, 20, 27],⟨areaIndex (0,7,8),true,(197571/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 189, 11, 26, 204, 193, 28],⟨areaIndex (4,7,9),true,(75973/500000)⟩⟩, .regular ⟨.polynomial 12,[217, 3, 23],⟨areaIndex (0,3,4),true,(260927/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(260927/500000)⟩, ⟨areaIndex (4,7,9),true,(75973/500000)⟩, ⟨areaIndex (0,7,8),true,(197571/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(67993/500000)⟩, ⟨areaIndex (0,4,7),true,(64939/250000)⟩, ⟨areaIndex (2,3,7),true,(100621/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(69769/500000)⟩, ⟨areaIndex (2,5,7),true,(104877/500000)⟩, ⟨areaIndex (0,2,9),true,(102887/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(85367/500000)⟩, ⟨areaIndex (3,4,8),true,(106201/1000000)⟩, ⟨areaIndex (3,5,9),true,(1227/10000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 13,[218, 22, 3],⟨areaIndex (0,3,5),true,(625217/1000000)⟩⟩, .regular ⟨.polynomial 14,[219, 3, 24],⟨areaIndex (0,3,8),true,(84243/200000)⟩⟩,
   .regular ⟨.polynomial 15,[217, 11, 195],⟨areaIndex (0,4,5),true,(178367/500000)⟩⟩, .regular ⟨.polynomial 37,[25, 9, 194],⟨areaIndex (0,5,9),true,(628769/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 32, 195],⟨areaIndex (2,5,9),true,(43311/100000)⟩⟩, .regular ⟨.polynomial 35,[15, 202, 198],⟨areaIndex (3,4,5),true,(292201/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (0,2,5),true,(178367/500000)⟩⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(707799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[196, 11, 30, 226, 231, 1],⟨areaIndex (0,2,7),true,(72449/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[197, 12, 31, 227, 17, 216, 4],⟨areaIndex (2,7,9),true,(130617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[197, 203, 19, 225, 1, 215, 17],⟨areaIndex (2,7,8),true,(23019/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[198, 204, 20, 226, 11, 5],⟨areaIndex (3,4,8),true,(106649/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(106649/1000000)⟩, ⟨areaIndex (2,7,8),true,(23019/200000)⟩, ⟨areaIndex (2,7,9),true,(130617/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(72449/500000)⟩, ⟨areaIndex (2,3,5),false,(707799/1000000)⟩, ⟨areaIndex (0,2,5),true,(178367/500000)⟩,
   ⟨areaIndex (3,4,5),true,(292201/1000000)⟩, ⟨areaIndex (2,5,9),true,(43311/100000)⟩, ⟨areaIndex (0,5,9),true,(628769/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(178367/500000)⟩, ⟨areaIndex (0,3,8),true,(84243/200000)⟩, ⟨areaIndex (0,3,5),true,(625217/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[199, 205, 21, 227, 24, 211, 23],⟨areaIndex (3,8,9),true,(1259/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[198, 204, 19, 35, 13, 7, 212],⟨areaIndex (3,4,7),true,(5319/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[199, 205, 20, 36, 12, 211, 1],⟨areaIndex (3,7,8),true,(131311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[196, 16, 5, 220, 8, 12, 11],⟨areaIndex (0,5,7),true,(199017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[196, 209, 213, 4, 15, 13],⟨areaIndex (0,5,8),true,(17119/100000)⟩⟩, .regular ⟨.polynomial 27,[235, 21, 3],⟨areaIndex (0,3,4),true,(130741/250000)⟩⟩,
   .regular ⟨.polynomial 0,[236, 2, 21],⟨areaIndex (0,3,5),true,(31351/50000)⟩⟩, .regular ⟨.polynomial 20,[234, 2, 212],⟨areaIndex (0,4,5),true,(35719/100000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 26, 211],⟨areaIndex (0,5,9),true,(157643/250000)⟩⟩, .regular ⟨.polynomial 21,[26, 226, 7],⟨areaIndex (2,3,4),true,(363829/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[227, 12, 23],⟨areaIndex (2,4,9),true,(375563/1000000)⟩⟩, .regular ⟨.polynomial 29,[30, 13, 214],⟨areaIndex (2,5,9),true,(433371/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(433371/1000000)⟩, ⟨areaIndex (2,4,9),true,(375563/1000000)⟩, ⟨areaIndex (2,3,4),true,(363829/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(157643/250000)⟩, ⟨areaIndex (0,4,5),true,(35719/100000)⟩, ⟨areaIndex (0,3,5),true,(31351/50000)⟩,
   ⟨areaIndex (0,3,4),true,(130741/250000)⟩, ⟨areaIndex (0,5,8),true,(17119/100000)⟩, ⟨areaIndex (0,5,7),true,(199017/500000)⟩,
   ⟨areaIndex (3,7,8),true,(131311/1000000)⟩, ⟨areaIndex (3,4,7),true,(5319/31250)⟩, ⟨areaIndex (3,8,9),true,(1259/12500)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 30,[12, 221, 217],⟨areaIndex (3,4,5),true,(292649/1000000)⟩⟩, .regular ⟨.polynomial 23,[248, 36, 6, 232, 17],⟨areaIndex (0,3,9),true,(123441/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 225, 0, 1, 215],⟨areaIndex (3,5,9),true,(3867/31250)⟩⟩, .regular ⟨.polynomial 32,[9, 220, 242, 2, 214],⟨areaIndex (3,4,8),true,(106853/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 221, 8, 225, 208],⟨areaIndex (0,5,8),true,(2681/15625)⟩⟩, .regular ⟨.polynomial 33,[253, 5, 8, 240, 213],⟨areaIndex (0,2,9),true,(103299/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[236, 248, 224, 253, 235, 11, 219],⟨areaIndex (2,5,7),true,(105101/500000)⟩⟩, .regular ⟨.polynomial 36,[249, 7, 226, 24, 5, 0, 23],⟨areaIndex (0,7,9),true,(140473/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[254, 227, 9, 250, 2, 18, 218],⟨areaIndex (2,3,7),true,(6313/62500)⟩⟩, .regular ⟨.polynomial 24,[256, 227, 14, 238, 26, 19, 25],⟨areaIndex (0,4,7),true,(10461/40000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 225, 233, 18, 8, 228, 220],⟨areaIndex (3,5,7),true,(68501/500000)⟩⟩, .regular ⟨.polynomial 25,[258, 227, 16, 24, 28, 20, 27],⟨areaIndex (0,7,8),true,(99629/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(99629/500000)⟩, ⟨areaIndex (3,5,7),true,(68501/500000)⟩, ⟨areaIndex (0,4,7),true,(10461/40000)⟩,
   ⟨areaIndex (2,3,7),true,(6313/62500)⟩, ⟨areaIndex (0,7,9),true,(140473/1000000)⟩, ⟨areaIndex (2,5,7),true,(105101/500000)⟩,
   ⟨areaIndex (0,2,9),true,(103299/1000000)⟩, ⟨areaIndex (0,5,8),true,(2681/15625)⟩, ⟨areaIndex (3,4,8),true,(106853/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(3867/31250)⟩, ⟨areaIndex (0,3,9),true,(123441/1000000)⟩, ⟨areaIndex (3,4,5),true,(292649/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 26,[14, 227, 11, 26, 242, 231, 28],⟨areaIndex (4,7,9),true,(38179/250000)⟩⟩, .regular ⟨.polynomial 12,[255, 3, 23],⟨areaIndex (0,3,4),true,(524733/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[256, 22, 3],⟨areaIndex (0,3,5),true,(157009/250000)⟩⟩, .regular ⟨.polynomial 14,[257, 3, 24],⟨areaIndex (0,3,8),true,(423569/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[255, 11, 233],⟨areaIndex (0,4,5),true,(22349/62500)⟩⟩, .regular ⟨.polynomial 37,[25, 9, 232],⟨areaIndex (0,5,9),true,(631507/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 32, 233],⟨areaIndex (2,5,9),true,(433819/1000000)⟩⟩, .regular ⟨.polynomial 35,[15, 240, 236],⟨areaIndex (3,4,5),true,(292853/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (0,2,5),true,(22349/62500)⟩⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(707147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[234, 11, 30, 264, 269, 1],⟨areaIndex (0,2,7),true,(5819/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[235, 12, 31, 265, 17, 254, 4],⟨areaIndex (2,7,9),true,(8173/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(8173/62500)⟩, ⟨areaIndex (0,2,7),true,(5819/40000)⟩, ⟨areaIndex (2,3,5),false,(707147/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(22349/62500)⟩, ⟨areaIndex (3,4,5),true,(292853/1000000)⟩, ⟨areaIndex (2,5,9),true,(433819/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(631507/1000000)⟩, ⟨areaIndex (0,4,5),true,(22349/62500)⟩, ⟨areaIndex (0,3,8),true,(423569/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(157009/250000)⟩, ⟨areaIndex (0,3,4),true,(524733/1000000)⟩, ⟨areaIndex (4,7,9),true,(38179/250000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[235, 241, 19, 263, 1, 253, 17],⟨areaIndex (2,7,8),true,(115229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[236, 242, 20, 264, 11, 5],⟨areaIndex (3,4,8),true,(13389/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[237, 243, 21, 265, 24, 249, 23],⟨areaIndex (3,8,9),true,(20203/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[236, 242, 19, 35, 13, 7, 250],⟨areaIndex (3,4,7),true,(17083/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[237, 243, 20, 36, 12, 249, 1],⟨areaIndex (3,7,8),true,(13171/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[234, 16, 5, 258, 8, 12, 11],⟨areaIndex (0,5,7),true,(399171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[234, 247, 251, 4, 15, 13],⟨areaIndex (0,5,8),true,(171829/1000000)⟩⟩, .regular ⟨.polynomial 27,[273, 21, 3],⟨areaIndex (0,3,4),true,(105071/200000)⟩⟩,
   .regular ⟨.polynomial 0,[274, 2, 21],⟨areaIndex (0,3,5),true,(629173/1000000)⟩⟩, .regular ⟨.polynomial 20,[272, 2, 250],⟨areaIndex (0,4,5),true,(357829/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 26, 249],⟨areaIndex (0,5,9),true,(158161/250000)⟩⟩, .regular ⟨.polynomial 21,[26, 264, 7],⟨areaIndex (2,3,4),true,(182419/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(182419/500000)⟩, ⟨areaIndex (0,5,9),true,(158161/250000)⟩, ⟨areaIndex (0,4,5),true,(357829/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(629173/1000000)⟩, ⟨areaIndex (0,3,4),true,(105071/200000)⟩, ⟨areaIndex (0,5,8),true,(171829/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(399171/1000000)⟩, ⟨areaIndex (3,7,8),true,(13171/100000)⟩, ⟨areaIndex (3,4,7),true,(17083/100000)⟩,
   ⟨areaIndex (3,8,9),true,(20203/200000)⟩, ⟨areaIndex (3,4,8),true,(13389/125000)⟩, ⟨areaIndex (2,7,8),true,(115229/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 22,[265, 12, 23],⟨areaIndex (2,4,9),true,(94121/250000)⟩⟩, .regular ⟨.polynomial 29,[30, 13, 252],⟨areaIndex (2,5,9),true,(43397/100000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 259, 255],⟨areaIndex (3,4,5),true,(36639/125000)⟩⟩, .regular ⟨.polynomial 23,[286, 36, 6, 270, 17],⟨areaIndex (0,3,9),true,(31047/250000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 263, 0, 1, 253],⟨areaIndex (3,5,9),true,(7773/62500)⟩⟩, .regular ⟨.polynomial 32,[9, 258, 280, 2, 252],⟨areaIndex (3,4,8),true,(107227/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 259, 8, 263, 246],⟨areaIndex (0,5,8),true,(17207/100000)⟩⟩, .regular ⟨.polynomial 33,[291, 5, 8, 278, 251],⟨areaIndex (0,2,9),true,(51779/500000)⟩⟩,
   .regular ⟨.polynomial 6,[274, 286, 262, 291, 273, 11, 257],⟨areaIndex (2,5,7),true,(6577/31250)⟩⟩, .regular ⟨.polynomial 36,[287, 7, 264, 24, 5, 0, 23],⟨areaIndex (0,7,9),true,(70531/500000)⟩⟩,
   .regular ⟨.polynomial 34,[292, 265, 9, 288, 2, 18, 256],⟨areaIndex (2,3,7),true,(101229/1000000)⟩⟩, .regular ⟨.polynomial 24,[294, 265, 14, 276, 26, 19, 25],⟨areaIndex (0,4,7),true,(32821/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(32821/125000)⟩, ⟨areaIndex (2,3,7),true,(101229/1000000)⟩, ⟨areaIndex (0,7,9),true,(70531/500000)⟩,
   ⟨areaIndex (2,5,7),true,(6577/31250)⟩, ⟨areaIndex (0,2,9),true,(51779/500000)⟩, ⟨areaIndex (0,5,8),true,(17207/100000)⟩,
   ⟨areaIndex (3,4,8),true,(107227/1000000)⟩, ⟨areaIndex (3,5,9),true,(7773/62500)⟩, ⟨areaIndex (0,3,9),true,(31047/250000)⟩,
   ⟨areaIndex (3,4,5),true,(36639/125000)⟩, ⟨areaIndex (2,5,9),true,(43397/100000)⟩, ⟨areaIndex (2,4,9),true,(94121/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 39,[295, 265, 281, 287, 27, 6, 260],⟨areaIndex (2,4,8),true,(7311/62500)⟩⟩, .regular ⟨.polynomial 38,[17, 264, 272, 19, 9, 267, 259],⟨areaIndex (3,5,7),true,(68807/500000)⟩⟩,
   .regular ⟨.polynomial 40,[297, 267, 14, 7, 296, 271, 263],⟨areaIndex (2,5,8),true,(39583/250000)⟩⟩, .regular ⟨.polynomial 25,[298, 267, 18, 26, 30, 22, 29],⟨areaIndex (0,7,8),true,(200271/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 267, 13, 28, 282, 271, 30],⟨areaIndex (4,7,9),true,(76569/500000)⟩⟩, .regular ⟨.polynomial 12,[295, 5, 25],⟨areaIndex (0,3,4),true,(263199/500000)⟩⟩,
   .regular ⟨.polynomial 13,[296, 24, 4],⟨areaIndex (0,3,5),true,(125957/200000)⟩⟩, .regular ⟨.polynomial 14,[297, 3, 26],⟨areaIndex (0,3,8),true,(424981/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[295, 13, 273],⟨areaIndex (0,4,5),true,(35807/100000)⟩⟩, .regular ⟨.polynomial 37,[27, 11, 272],⟨areaIndex (0,5,9),true,(633233/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 287, 30],⟨areaIndex (2,3,4),true,(365059/1000000)⟩⟩, .regular ⟨.polynomial 16,[14, 35, 274],⟨areaIndex (2,5,9),true,(54279/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(54279/125000)⟩, ⟨areaIndex (2,3,4),true,(365059/1000000)⟩, ⟨areaIndex (0,5,9),true,(633233/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(35807/100000)⟩, ⟨areaIndex (0,3,8),true,(424981/1000000)⟩, ⟨areaIndex (0,3,5),true,(125957/200000)⟩,
   ⟨areaIndex (0,3,4),true,(263199/500000)⟩, ⟨areaIndex (4,7,9),true,(76569/500000)⟩, ⟨areaIndex (0,7,8),true,(200271/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(39583/250000)⟩, ⟨areaIndex (3,5,7),true,(68807/500000)⟩, ⟨areaIndex (2,4,8),true,(7311/62500)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 35,[18, 281, 277],⟨areaIndex (3,4,5),true,(293227/1000000)⟩⟩, .regular ⟨.polynomial 18,[4],⟨areaIndex (0,2,5),true,(35807/100000)⟩⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(706773/1000000)⟩⟩, .regular ⟨.polynomial 42,[4],⟨areaIndex (2,4,5),false,(634941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[276, 14, 34, 306, 311, 2],⟨areaIndex (0,2,7),true,(72917/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[277, 15, 35, 307, 21, 296, 5],⟨areaIndex (2,7,9),true,(130859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[277, 283, 23, 305, 1, 295, 21],⟨areaIndex (2,7,8),true,(11531/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[278, 284, 24, 306, 27, 290, 26],⟨areaIndex (3,8,9),true,(20239/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[277, 283, 22, 38, 14, 7, 291],⟨areaIndex (3,4,7),true,(171201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[278, 284, 23, 39, 13, 290, 1],⟨areaIndex (3,7,8),true,(8247/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[6, 287, 19, 21, 11, 9],⟨areaIndex (3,4,8),true,(107491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[276, 18, 5, 300, 9, 14, 13],⟨areaIndex (0,5,7),true,(79969/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(79969/200000)⟩, ⟨areaIndex (3,4,8),true,(107491/1000000)⟩, ⟨areaIndex (3,7,8),true,(8247/62500)⟩,
   ⟨areaIndex (3,4,7),true,(171201/1000000)⟩, ⟨areaIndex (3,8,9),true,(20239/200000)⟩, ⟨areaIndex (2,7,8),true,(11531/100000)⟩,
   ⟨areaIndex (2,7,9),true,(130859/1000000)⟩, ⟨areaIndex (0,2,7),true,(72917/500000)⟩, ⟨areaIndex (2,4,5),false,(634941/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(706773/1000000)⟩, ⟨areaIndex (0,2,5),true,(35807/100000)⟩, ⟨areaIndex (3,4,5),true,(293227/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[276, 289, 293, 1, 17, 15],⟨areaIndex (0,5,8),true,(172219/1000000)⟩⟩, .regular ⟨.polynomial 27,[315, 25, 4],⟨areaIndex (0,3,4),true,(526769/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[316, 2, 24],⟨areaIndex (0,3,5),true,(630459/1000000)⟩⟩, .regular ⟨.polynomial 20,[314, 2, 292],⟨areaIndex (0,4,5),true,(358219/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 30, 291],⟨areaIndex (0,5,9),true,(633907/1000000)⟩⟩, .regular ⟨.polynomial 21,[30, 306, 8],⟨areaIndex (2,3,4),true,(36543/100000)⟩⟩,
   .regular ⟨.polynomial 22,[307, 12, 25],⟨areaIndex (2,4,9),true,(376997/1000000)⟩⟩, .regular ⟨.polynomial 29,[34, 13, 294],⟨areaIndex (2,5,9),true,(434323/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 301, 297],⟨areaIndex (3,4,5),true,(293491/1000000)⟩⟩, .regular ⟨.polynomial 23,[328, 40, 6, 312, 18],⟨areaIndex (0,3,9),true,(15579/125000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 305, 0, 1, 295],⟨areaIndex (3,5,9),true,(124757/1000000)⟩⟩, .regular ⟨.polynomial 43,[5, 300, 34, 2, 19],⟨areaIndex (3,4,8),true,(53797/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(53797/500000)⟩, ⟨areaIndex (3,5,9),true,(124757/1000000)⟩, ⟨areaIndex (0,3,9),true,(15579/125000)⟩,
   ⟨areaIndex (3,4,5),true,(293491/1000000)⟩, ⟨areaIndex (2,5,9),true,(434323/1000000)⟩, ⟨areaIndex (2,4,9),true,(376997/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(36543/100000)⟩, ⟨areaIndex (0,5,9),true,(633907/1000000)⟩, ⟨areaIndex (0,4,5),true,(358219/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(630459/1000000)⟩, ⟨areaIndex (0,3,4),true,(526769/1000000)⟩, ⟨areaIndex (0,5,8),true,(172219/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 5,[9, 301, 8, 305, 288],⟨areaIndex (0,5,8),true,(86181/500000)⟩⟩, .regular ⟨.polynomial 33,[333, 5, 8, 320, 293],⟨areaIndex (0,2,9),true,(20743/200000)⟩⟩,
   .regular ⟨.polynomial 6,[316, 328, 304, 333, 315, 11, 299],⟨areaIndex (2,5,7),true,(210621/1000000)⟩⟩, .regular ⟨.polynomial 36,[329, 7, 306, 25, 5, 0, 24],⟨areaIndex (0,7,9),true,(141407/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[334, 307, 9, 330, 2, 19, 298],⟨areaIndex (2,3,7),true,(50679/500000)⟩⟩, .regular ⟨.polynomial 24,[336, 307, 14, 318, 27, 20, 26],⟨areaIndex (0,4,7),true,(131591/500000)⟩⟩,
   .regular ⟨.polynomial 39,[337, 307, 323, 329, 28, 6, 302],⟨areaIndex (2,4,8),true,(58593/500000)⟩⟩, .regular ⟨.polynomial 38,[17, 306, 314, 19, 9, 309, 301],⟨areaIndex (3,5,7),true,(137977/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[339, 309, 14, 7, 338, 313, 305],⟨areaIndex (2,5,8),true,(31721/200000)⟩⟩, .regular ⟨.polynomial 25,[340, 309, 18, 26, 31, 23, 30],⟨areaIndex (0,7,8),true,(25109/125000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 309, 13, 28, 324, 313, 31],⟨areaIndex (4,7,9),true,(38351/250000)⟩⟩, .regular ⟨.polynomial 12,[337, 5, 26],⟨areaIndex (0,3,4),true,(527383/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(527383/1000000)⟩, ⟨areaIndex (4,7,9),true,(38351/250000)⟩, ⟨areaIndex (0,7,8),true,(25109/125000)⟩,
   ⟨areaIndex (2,5,8),true,(31721/200000)⟩, ⟨areaIndex (3,5,7),true,(137977/1000000)⟩, ⟨areaIndex (2,4,8),true,(58593/500000)⟩,
   ⟨areaIndex (0,4,7),true,(131591/500000)⟩, ⟨areaIndex (2,3,7),true,(50679/500000)⟩, ⟨areaIndex (0,7,9),true,(141407/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(210621/1000000)⟩, ⟨areaIndex (0,2,9),true,(20743/200000)⟩, ⟨areaIndex (0,5,8),true,(86181/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 13,[338, 24, 4],⟨areaIndex (0,3,5),true,(315411/500000)⟩⟩, .regular ⟨.polynomial 14,[339, 3, 27],⟨areaIndex (0,3,8),true,(13307/31250)⟩⟩,
   .regular ⟨.polynomial 15,[337, 13, 315],⟨areaIndex (0,4,5),true,(179181/500000)⟩⟩, .regular ⟨.polynomial 37,[27, 11, 314],⟨areaIndex (0,5,9),true,(158563/250000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 329, 31],⟨areaIndex (2,3,4),true,(365559/1000000)⟩⟩, .regular ⟨.polynomial 16,[14, 35, 316],⟨areaIndex (2,5,9),true,(5431/12500)⟩⟩,
   .regular ⟨.polynomial 35,[18, 323, 319],⟨areaIndex (3,4,5),true,(146797/500000)⟩⟩, .regular ⟨.polynomial 18,[4],⟨areaIndex (0,2,5),true,(179181/500000)⟩⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(353203/500000)⟩⟩, .regular ⟨.polynomial 42,[4],⟨areaIndex (2,4,5),false,(634441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[318, 14, 34, 348, 353, 2],⟨areaIndex (0,2,7),true,(146047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[319, 15, 35, 349, 21, 338, 5],⟨areaIndex (2,7,9),true,(26183/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(26183/200000)⟩, ⟨areaIndex (0,2,7),true,(146047/1000000)⟩, ⟨areaIndex (2,4,5),false,(634441/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(353203/500000)⟩, ⟨areaIndex (0,2,5),true,(179181/500000)⟩, ⟨areaIndex (3,4,5),true,(146797/500000)⟩,
   ⟨areaIndex (2,5,9),true,(5431/12500)⟩, ⟨areaIndex (2,3,4),true,(365559/1000000)⟩, ⟨areaIndex (0,5,9),true,(158563/250000)⟩,
   ⟨areaIndex (0,4,5),true,(179181/500000)⟩, ⟨areaIndex (0,3,8),true,(13307/31250)⟩, ⟨areaIndex (0,3,5),true,(315411/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[319, 325, 23, 347, 1, 337, 21],⟨areaIndex (2,7,8),true,(115359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[320, 326, 24, 348, 27, 332, 26],⟨areaIndex (3,8,9),true,(12663/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[319, 325, 22, 38, 14, 7, 333],⟨areaIndex (3,4,7),true,(42861/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[320, 326, 23, 39, 13, 332, 1],⟨areaIndex (3,7,8),true,(66049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[6, 329, 19, 21, 11, 9],⟨areaIndex (3,4,8),true,(53907/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[318, 18, 5, 342, 9, 14, 13],⟨areaIndex (0,5,7),true,(400247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[318, 331, 335, 1, 17, 15],⟨areaIndex (0,5,8),true,(172451/1000000)⟩⟩, .regular ⟨.polynomial 27,[357, 25, 4],⟨areaIndex (0,3,4),true,(263813/500000)⟩⟩,
   .regular ⟨.polynomial 0,[358, 2, 24],⟨areaIndex (0,3,5),true,(78903/125000)⟩⟩, .regular ⟨.polynomial 20,[356, 2, 334],⟨areaIndex (0,4,5),true,(358451/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 30, 333],⟨areaIndex (0,5,9),true,(317327/500000)⟩⟩, .regular ⟨.polynomial 21,[30, 348, 8],⟨areaIndex (2,3,4),true,(182901/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(182901/500000)⟩, ⟨areaIndex (0,5,9),true,(317327/500000)⟩, ⟨areaIndex (0,4,5),true,(358451/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(78903/125000)⟩, ⟨areaIndex (0,3,4),true,(263813/500000)⟩, ⟨areaIndex (0,5,8),true,(172451/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(400247/1000000)⟩, ⟨areaIndex (3,4,8),true,(53907/500000)⟩, ⟨areaIndex (3,7,8),true,(66049/500000)⟩,
   ⟨areaIndex (3,4,7),true,(42861/250000)⟩, ⟨areaIndex (3,8,9),true,(12663/125000)⟩, ⟨areaIndex (2,7,8),true,(115359/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 22,[349, 12, 25],⟨areaIndex (2,4,9),true,(377319/1000000)⟩⟩, .regular ⟨.polynomial 29,[34, 13, 336],⟨areaIndex (2,5,9),true,(54317/125000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 343, 339],⟨areaIndex (3,4,5),true,(146907/500000)⟩⟩, .regular ⟨.polynomial 23,[370, 40, 6, 354, 18],⟨areaIndex (0,3,9),true,(1952/15625)⟩⟩,
   .regular ⟨.polynomial 31,[7, 347, 0, 1, 337],⟨areaIndex (3,5,9),true,(125017/1000000)⟩⟩, .regular ⟨.polynomial 43,[5, 342, 34, 2, 19],⟨areaIndex (3,4,8),true,(10789/100000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 343, 8, 347, 330],⟨areaIndex (0,5,8),true,(21567/125000)⟩⟩, .regular ⟨.polynomial 33,[375, 5, 8, 362, 335],⟨areaIndex (0,2,9),true,(1622/15625)⟩⟩,
   .regular ⟨.polynomial 6,[358, 370, 346, 375, 357, 11, 341],⟨areaIndex (2,5,7),true,(105357/500000)⟩⟩, .regular ⟨.polynomial 36,[371, 7, 348, 25, 5, 0, 24],⟨areaIndex (0,7,9),true,(141651/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[376, 349, 9, 372, 2, 19, 340],⟨areaIndex (2,3,7),true,(101439/1000000)⟩⟩, .regular ⟨.polynomial 39,[378, 348, 364, 370, 27, 5, 343],⟨areaIndex (2,4,8),true,(117343/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(117343/1000000)⟩, ⟨areaIndex (2,3,7),true,(101439/1000000)⟩, ⟨areaIndex (0,7,9),true,(141651/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(105357/500000)⟩, ⟨areaIndex (0,2,9),true,(1622/15625)⟩, ⟨areaIndex (0,5,8),true,(21567/125000)⟩,
   ⟨areaIndex (3,4,8),true,(10789/100000)⟩, ⟨areaIndex (3,5,9),true,(125017/1000000)⟩, ⟨areaIndex (0,3,9),true,(1952/15625)⟩,
   ⟨areaIndex (3,4,5),true,(146907/500000)⟩, ⟨areaIndex (2,5,9),true,(54317/125000)⟩, ⟨areaIndex (2,4,9),true,(377319/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 38,[16, 347, 355, 18, 8, 350, 342],⟨areaIndex (3,5,7),true,(34551/250000)⟩⟩, .regular ⟨.polynomial 40,[380, 350, 13, 6, 379, 354, 346],⟨areaIndex (2,5,8),true,(158773/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[381, 350, 17, 25, 30, 22, 29],⟨areaIndex (0,7,8),true,(100637/500000)⟩⟩, .regular ⟨.polynomial 26,[15, 350, 12, 27, 365, 354, 30],⟨areaIndex (4,7,9),true,(9601/62500)⟩⟩,
   .regular ⟨.polynomial 13,[378, 22, 3],⟨areaIndex (0,3,5),true,(631451/1000000)⟩⟩, .regular ⟨.polynomial 14,[379, 2, 25],⟨areaIndex (0,3,8),true,(106593/250000)⟩⟩,
   .regular ⟨.polynomial 15,[377, 11, 355],⟨areaIndex (0,4,5),true,(44817/125000)⟩⟩, .regular ⟨.polynomial 37,[25, 9, 354],⟨areaIndex (0,5,9),true,(317449/500000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 369, 29],⟨areaIndex (2,3,4),true,(365883/1000000)⟩⟩, .regular ⟨.polynomial 44,[370, 33, 5],⟨areaIndex (2,4,9),true,(377531/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[16, 363, 359],⟨areaIndex (3,4,5),true,(29389/100000)⟩⟩, .regular ⟨.polynomial 18,[4],⟨areaIndex (0,2,5),true,(44817/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(44817/125000)⟩, ⟨areaIndex (3,4,5),true,(29389/100000)⟩, ⟨areaIndex (2,4,9),true,(377531/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(365883/1000000)⟩, ⟨areaIndex (0,5,9),true,(317449/500000)⟩, ⟨areaIndex (0,4,5),true,(44817/125000)⟩,
   ⟨areaIndex (0,3,8),true,(106593/250000)⟩, ⟨areaIndex (0,3,5),true,(631451/1000000)⟩, ⟨areaIndex (4,7,9),true,(9601/62500)⟩,
   ⟨areaIndex (0,7,8),true,(100637/500000)⟩, ⟨areaIndex (2,5,8),true,(158773/1000000)⟩, ⟨areaIndex (3,5,7),true,(34551/250000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(70611/100000)⟩⟩, .regular ⟨.polynomial 42,[4],⟨areaIndex (2,4,5),false,(634117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[357, 363, 19, 385, 22, 369, 21],⟨areaIndex (3,8,9),true,(101377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[356, 362, 17, 33, 9, 368, 0],⟨areaIndex (3,7,8),true,(132193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[2, 365, 14, 16, 7, 5],⟨areaIndex (3,4,8),true,(27011/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[353, 366, 370, 0, 12, 10],⟨areaIndex (0,5,8),true,(172591/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(172591/1000000)⟩, ⟨areaIndex (3,4,8),true,(27011/250000)⟩, ⟨areaIndex (3,7,8),true,(132193/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(101377/1000000)⟩, ⟨areaIndex (2,4,5),false,(634117/1000000)⟩, ⟨areaIndex (2,3,5),false,(70611/100000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(44817/125000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(44817/125000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(172591/1000000)⟩, ⟨areaIndex (0,5,9),true,(317449/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),false,(70611/100000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(634117/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(377531/1000000)⟩, ⟨areaIndex (3,4,5),true,(29389/100000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(132193/1000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(9601/62500)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmpmmpStage0
