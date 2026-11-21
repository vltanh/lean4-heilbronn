module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmppmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmppmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((62571/500000),(593731/1000000)), ((53151/500000),(121913/250000)), ((347/500),(423449/500000)), ((214539/500000),(181517/250000)), ((347/500),(423449/500000)), ((141247/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((372039/1000000),(87333/125000)), ((70293/125000),(838441/1000000)), ((7137/62500),(227491/500000)), ((88771/250000),(208857/250000)), ((873223/1000000),(1)), ((125157/1000000),(6698/15625))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (3,5,7) false, Bracket.fact (1,4,7) true,
   Bracket.fact (5,8,9) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,5,7) false, Bracket.fact (4,7,9) true,
   Bracket.fact (1,5,8) false, Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(27505695359/50000000000)⟩, ⟨areaIndex (2,5,9),false,(4714831/7812500)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (2,4,5),false,(423449/500000)⟩, ⟨areaIndex (2,3,5),false,(101236399/125000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (1,4,5),false,(423449/500000)⟩, ⟨areaIndex (0,4,5),false,(185228872621/250000000000)⟩, ⟨areaIndex (0,3,4),false,(41495401/62500000)⟩,
   ⟨areaIndex (0,2,4),false,(423449/500000)⟩, ⟨areaIndex (0,1,4),false,(350473743413/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(3097669/7812500)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(22494304641/50000000000)⟩, ⟨areaIndex (2,3,4),true,(76551/500000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,5),true,(12467780417/25000000000)⟩, ⟨areaIndex (1,3,4),true,(31438871909/125000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(51587/250000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(469314380987/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(21004599/62500000)⟩, ⟨areaIndex (0,1,7),true,(46516575771/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (27505695359/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (4714831/7812500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (153/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (423449/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (101236399/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (153/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (423449/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (185228872621/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (41495401/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (423449/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (350473743413/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (3097669/7812500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (22494304641/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (76551/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (12467780417/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (31438871909/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (51587/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (469314380987/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (347/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (21004599/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (46516575771/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 4 2 5 8 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 3 5 0 1 4 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 5 1 4 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 5 8 2 3 4 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 8 0 2 3 4

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,4,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (1,5,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (2,4,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (2,5,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (2,5,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,4,5,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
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

def relation23 : Relation := .fan (2,3,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,5,9) 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (3,4,5) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (3,4,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 1 4 2 3 5 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 1 4 2 5 8 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 8 3 4 5 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 3 7 2 4 5 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 4 7 2 3 5 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 5 7 2 3 4 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 5 9 1 4 7 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 5 9 2 4 7 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 7 8 2 3 4 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,3,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (3,4,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (4,5,7,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (4,7,8,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def terms48 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .fan (2,4,5) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,4,8) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (4,8,9) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨4,1,2,7,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨4,1,3,7,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hbox hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[43, 38, 28],⟨areaIndex (0,1,4),true,(279033/1000000)⟩⟩, .regular ⟨.polynomial 1,[34, 24, 33, 26, 3],⟨areaIndex (1,2,3),true,(27311/250000)⟩⟩,
   .regular ⟨.polynomial 2,[27, 22, 25, 24, 6],⟨areaIndex (2,4,9),true,(66217/500000)⟩⟩, .regular ⟨.polynomial 3,[27, 20, 26, 22, 8],⟨areaIndex (3,5,9),true,(55381/250000)⟩⟩,
   .regular ⟨.polynomial 4,[45, 32, 42, 37, 14],⟨areaIndex (2,4,7),true,(23891/200000)⟩⟩, .regular ⟨.polynomial 5,[44, 33, 43, 34, 15],⟨areaIndex (4,5,7),true,(25819/200000)⟩⟩,
   .regular ⟨.polynomial 6,[30, 17, 27, 2, 7],⟨areaIndex (3,5,8),true,(20693/200000)⟩⟩, .regular ⟨.polynomial 7,[29, 18, 28, 21, 8],⟨areaIndex (4,5,8),true,(168047/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[29, 44, 19, 49, 28, 45, 15],⟨areaIndex (2,8,9),true,(181039/1000000)⟩⟩, .regular ⟨.polynomial 9,[8, 25, 37, 49, 47, 39, 9],⟨areaIndex (0,1,7),true,(22331/125000)⟩⟩,
   .regular ⟨.polynomial 10,[38, 3, 23, 40, 37, 26, 10],⟨areaIndex (1,7,8),true,(18621/125000)⟩⟩, .regular ⟨.polynomial 11,[36, 22, 28, 32, 34, 3, 13],⟨areaIndex (3,5,8),true,(31467/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(31467/250000)⟩, ⟨areaIndex (1,7,8),true,(18621/125000)⟩, ⟨areaIndex (0,1,7),true,(22331/125000)⟩,
   ⟨areaIndex (2,8,9),true,(181039/1000000)⟩, ⟨areaIndex (4,5,8),true,(168047/1000000)⟩, ⟨areaIndex (3,5,8),true,(20693/200000)⟩,
   ⟨areaIndex (4,5,7),true,(25819/200000)⟩, ⟨areaIndex (2,4,7),true,(23891/200000)⟩, ⟨areaIndex (3,5,9),true,(55381/250000)⟩,
   ⟨areaIndex (2,4,9),true,(66217/500000)⟩, ⟨areaIndex (1,2,3),true,(27311/250000)⟩, ⟨areaIndex (0,1,4),true,(279033/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[54, 25, 37, 46, 53, 27, 20],⟨areaIndex (2,7,8),true,(82867/500000)⟩⟩, .regular ⟨.polynomial 13,[50, 48, 5],⟨areaIndex (0,4,5),true,(354047/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[42, 3, 27],⟨areaIndex (1,4,8),true,(41871/125000)⟩⟩, .regular ⟨.polynomial 15,[41, 4, 27],⟨areaIndex (1,5,7),true,(41871/125000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 3, 29],⟨areaIndex (2,4,8),true,(378189/1000000)⟩⟩, .regular ⟨.polynomial 17,[38, 4, 29],⟨areaIndex (2,5,7),true,(175867/500000)⟩⟩,
   .regular ⟨.polynomial 18,[39, 9, 29],⟨areaIndex (2,5,9),true,(367039/1000000)⟩⟩, .regular ⟨.polynomial 19,[37, 35, 13],⟨areaIndex (3,4,5),true,(63019/200000)⟩⟩,
   .regular ⟨.polynomial 20,[1],⟨areaIndex (4,5,9),false,(632961/1000000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (0,2,5),true,(354047/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,5),false,(136981/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,4,5, false⟩,[33, 51, 61, 13, 9, 52],⟨areaIndex (4,5,7),true,(34763/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(34763/250000)⟩, ⟨areaIndex (2,3,5),false,(136981/200000)⟩, ⟨areaIndex (0,2,5),true,(354047/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(632961/1000000)⟩, ⟨areaIndex (3,4,5),true,(63019/200000)⟩, ⟨areaIndex (2,5,9),true,(367039/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(175867/500000)⟩, ⟨areaIndex (2,4,8),true,(378189/1000000)⟩, ⟨areaIndex (1,5,7),true,(41871/125000)⟩,
   ⟨areaIndex (1,4,8),true,(41871/125000)⟩, ⟨areaIndex (0,4,5),true,(354047/1000000)⟩, ⟨areaIndex (2,7,8),true,(82867/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[30, 0, 8, 52, 22, 49, 48],⟨areaIndex (2,3,7),true,(163997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[31, 17, 51, 10, 23, 50, 49],⟨areaIndex (2,3,8),true,(31099/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[32, 18, 52, 11, 58, 23, 7],⟨areaIndex (2,8,9),true,(205719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[4, 15, 48, 1, 60, 58, 33],⟨areaIndex (1,4,8),false,(504191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[5, 16, 49, 2, 53, 31],⟨areaIndex (2,4,8),false,(22219/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[6, 17, 50, 3, 51, 9],⟨areaIndex (4,5,8),true,(42581/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[33, 6, 12, 25, 53, 47, 26],⟨areaIndex (3,7,9),true,(13891/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, false⟩,[2, 44, 18, 26, 53, 1],⟨areaIndex (4,5,7),true,(7641/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,5,9, true⟩,[3, 45, 19, 27, 13, 11, 43],⟨areaIndex (5,7,9),false,(309419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,7, false⟩,[34, 44, 6, 54, 8, 49, 2],⟨areaIndex (3,7,8),true,(53367/500000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 55, 22],⟨areaIndex (2,3,5),true,(23383/50000)⟩⟩, .regular ⟨.polynomial 24,[56, 8, 46],⟨areaIndex (2,5,9),true,(391719/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(391719/1000000)⟩, ⟨areaIndex (2,3,5),true,(23383/50000)⟩, ⟨areaIndex (3,7,8),true,(53367/500000)⟩,
   ⟨areaIndex (5,7,9),false,(309419/1000000)⟩, ⟨areaIndex (4,5,7),true,(7641/50000)⟩, ⟨areaIndex (3,7,9),true,(13891/125000)⟩,
   ⟨areaIndex (4,5,8),true,(42581/250000)⟩, ⟨areaIndex (2,4,8),false,(22219/40000)⟩, ⟨areaIndex (1,4,8),false,(504191/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(205719/1000000)⟩, ⟨areaIndex (2,3,8),true,(31099/125000)⟩, ⟨areaIndex (2,3,7),true,(163997/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 25,[54, 52, 4],⟨areaIndex (3,4,5),true,(16941/50000)⟩⟩, .regular ⟨.polynomial 26,[55, 3, 50],⟨areaIndex (3,4,8),true,(146367/500000)⟩⟩,
   .regular ⟨.polynomial 27,[82, 60, 16, 71, 47],⟨areaIndex (1,2,5),true,(162473/1000000)⟩⟩, .regular ⟨.polynomial 2,[64, 3, 62, 61, 16],⟨areaIndex (2,4,9),true,(90899/500000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 57, 63, 3, 45],⟨areaIndex (3,5,9),true,(122553/500000)⟩⟩, .regular ⟨.polynomial 28,[72, 54, 69, 3, 13],⟨areaIndex (3,4,7),true,(25097/250000)⟩⟩,
   .regular ⟨.polynomial 29,[71, 55, 70, 12, 14],⟨areaIndex (4,5,7),true,(159427/1000000)⟩⟩, .regular ⟨.polynomial 30,[65, 60, 3, 6, 48],⟨areaIndex (4,5,9),true,(206109/500000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 14, 73, 65, 47],⟨areaIndex (1,5,8),true,(21777/200000)⟩⟩, .regular ⟨.polynomial 32,[6, 1, 74, 9, 48],⟨areaIndex (1,5,9),true,(5001/12500)⟩⟩,
   .regular ⟨.polynomial 33,[68, 5, 10, 9, 23],⟨areaIndex (4,5,9),true,(221071/500000)⟩⟩, .regular ⟨.polynomial 7,[69, 58, 68, 0, 48],⟨areaIndex (4,5,8),true,(175081/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(175081/1000000)⟩, ⟨areaIndex (4,5,9),true,(221071/500000)⟩, ⟨areaIndex (1,5,9),true,(5001/12500)⟩,
   ⟨areaIndex (1,5,8),true,(21777/200000)⟩, ⟨areaIndex (4,5,9),true,(206109/500000)⟩, ⟨areaIndex (4,5,7),true,(159427/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(25097/250000)⟩, ⟨areaIndex (3,5,9),true,(122553/500000)⟩, ⟨areaIndex (2,4,9),true,(90899/500000)⟩,
   ⟨areaIndex (1,2,5),true,(162473/1000000)⟩, ⟨areaIndex (3,4,8),true,(146367/500000)⟩, ⟨areaIndex (3,4,5),true,(16941/50000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 34,[71, 1, 12, 65, 50],⟨areaIndex (3,5,9),true,(63357/250000)⟩⟩, .regular ⟨.polynomial 35,[0, 82, 13, 80, 72, 78, 26],⟨areaIndex (1,4,9),true,(157217/500000)⟩⟩,
   .regular ⟨.polynomial 36,[71, 0, 61, 83, 14, 35, 56],⟨areaIndex (2,8,9),true,(106061/500000)⟩⟩, .regular ⟨.polynomial 37,[14, 0, 2, 34, 68, 72, 30],⟨areaIndex (2,3,8),true,(278633/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[74, 21, 16, 10, 12, 68, 31],⟨areaIndex (2,3,7),true,(105341/500000)⟩⟩, .regular ⟨.polynomial 39,[4, 48, 17, 11, 76, 10, 30],⟨areaIndex (4,7,9),true,(123263/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[71, 36, 14, 70, 77, 11, 21],⟨areaIndex (2,3,4),true,(104139/500000)⟩⟩, .regular ⟨.polynomial 40,[72, 37, 15, 71, 78, 12, 60],⟨areaIndex (5,7,9),true,(42121/200000)⟩⟩,
   .regular ⟨.polynomial 11,[1, 67, 73, 77, 79, 8, 58],⟨areaIndex (3,5,8),true,(5791/40000)⟩⟩, .regular ⟨.polynomial 41,[85, 68, 70, 11, 42, 1, 36],⟨areaIndex (1,7,8),true,(183901/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[53, 69, 71, 22, 41, 2, 37],⟨areaIndex (2,7,8),true,(10047/50000)⟩⟩, .regular ⟨.polynomial 43,[76, 0, 19, 25, 82, 72, 64],⟨areaIndex (7,8,9),true,(76373/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(76373/500000)⟩, ⟨areaIndex (2,7,8),true,(10047/50000)⟩, ⟨areaIndex (1,7,8),true,(183901/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(5791/40000)⟩, ⟨areaIndex (5,7,9),true,(42121/200000)⟩, ⟨areaIndex (2,3,4),true,(104139/500000)⟩,
   ⟨areaIndex (4,7,9),true,(123263/1000000)⟩, ⟨areaIndex (2,3,7),true,(105341/500000)⟩, ⟨areaIndex (2,3,8),true,(278633/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(106061/500000)⟩, ⟨areaIndex (1,4,9),true,(157217/500000)⟩, ⟨areaIndex (3,5,9),true,(63357/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 14,[88, 2, 73],⟨areaIndex (1,4,8),true,(369901/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 82, 4],⟨areaIndex (2,3,5),true,(64551/125000)⟩⟩,
   .regular ⟨.polynomial 16,[57, 3, 75],⟨areaIndex (2,4,8),true,(82679/200000)⟩⟩, .regular ⟨.polynomial 17,[84, 4, 75],⟨areaIndex (2,5,7),true,(19347/50000)⟩⟩,
   .regular ⟨.polynomial 18,[85, 13, 75],⟨areaIndex (2,5,9),true,(199061/500000)⟩⟩, .regular ⟨.polynomial 19,[23, 81, 22],⟨areaIndex (3,4,5),true,(70563/200000)⟩⟩,
   .regular ⟨.polynomial 45,[24, 32, 79],⟨areaIndex (3,4,8),true,(150061/500000)⟩⟩, .regular ⟨.polynomial 46,[24, 13, 11],⟨areaIndex (4,5,9),true,(98659/200000)⟩⟩,
   .regular ⟨.polynomial 47,[81, 14, 8],⟨areaIndex (4,8,9),true,(369009/1000000)⟩⟩, .regular ⟨.polynomial 20,[1],⟨areaIndex (2,5,9),false,(101341/200000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (4,5,9),false,(300939/500000)⟩⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (2,3,5),false,(129437/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(129437/200000)⟩, ⟨areaIndex (4,5,9),false,(300939/500000)⟩, ⟨areaIndex (2,5,9),false,(101341/200000)⟩,
   ⟨areaIndex (4,8,9),true,(369009/1000000)⟩, ⟨areaIndex (4,5,9),true,(98659/200000)⟩, ⟨areaIndex (3,4,8),true,(150061/500000)⟩,
   ⟨areaIndex (3,4,5),true,(70563/200000)⟩, ⟨areaIndex (2,5,9),true,(199061/500000)⟩, ⟨areaIndex (2,5,7),true,(19347/50000)⟩,
   ⟨areaIndex (2,4,8),true,(82679/200000)⟩, ⟨areaIndex (2,3,5),true,(64551/125000)⟩, ⟨areaIndex (1,4,8),true,(369901/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 22,[10],⟨areaIndex (3,4,5),false,(60449/125000)⟩⟩, .regular ⟨.polynomial 48,[18],⟨areaIndex (2,4,5),false,(395861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[80, 26, 29, 13, 72, 19, 12],⟨areaIndex (2,3,8),true,(149907/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[81, 27, 30, 14, 107, 35, 10],⟨areaIndex (2,8,9),true,(47537/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,4,5, false⟩,[48, 89, 18, 104, 105, 28],⟨areaIndex (4,5,7),true,(32061/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[5, 20, 98, 2, 22, 3],⟨areaIndex (2,4,8),false,(94183/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[6, 21, 99, 3, 83, 5],⟨areaIndex (3,4,8),false,(374373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[7, 22, 100, 4, 101, 13],⟨areaIndex (4,5,8),true,(102973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[8, 23, 101, 5, 82, 97, 9],⟨areaIndex (4,8,9),false,(435837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 4, 17, 76, 104, 98, 32],⟨areaIndex (3,7,9),true,(23441/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[8, 2, 103, 19, 105, 99, 33],⟨areaIndex (3,8,9),true,(88383/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, false⟩,[5, 96, 24, 78, 28, 16],⟨areaIndex (3,4,7),true,(117263/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(117263/1000000)⟩, ⟨areaIndex (3,8,9),true,(88383/500000)⟩, ⟨areaIndex (3,7,9),true,(23441/200000)⟩,
   ⟨areaIndex (4,8,9),false,(435837/1000000)⟩, ⟨areaIndex (4,5,8),true,(102973/500000)⟩, ⟨areaIndex (3,4,8),false,(374373/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(94183/200000)⟩, ⟨areaIndex (4,5,7),true,(32061/200000)⟩, ⟨areaIndex (2,8,9),true,(47537/200000)⟩,
   ⟨areaIndex (2,3,8),true,(149907/500000)⟩, ⟨areaIndex (2,4,5),false,(395861/500000)⟩, ⟨areaIndex (3,4,5),false,(60449/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,4,5, false⟩,[6, 97, 25, 79, 106, 4],⟨areaIndex (4,5,7),true,(94649/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,9, true⟩,[7, 98, 26, 80, 45, 16],⟨areaIndex (4,7,9),true,(129507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,4, true⟩,[16, 97, 10, 107, 119, 92, 36],⟨areaIndex (1,4,8),false,(220219/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 98, 11, 108, 13, 47],⟨areaIndex (2,4,8),false,(116933/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,7, false⟩,[18, 99, 12, 109, 35, 104, 6],⟨areaIndex (3,7,8),true,(119041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 100, 13, 110, 111, 21],⟨areaIndex (4,5,8),true,(108957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[17, 5, 106, 6, 7, 21, 101],⟨areaIndex (7,8,9),true,(178869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,3,4, true⟩,[12, 104, 2, 7, 12],⟨areaIndex (3,4,7),false,(40583/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,4, true⟩,[11, 1, 6, 105, 4, 52],⟨areaIndex (2,4,7),false,(5487/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,8, true⟩,[12, 2, 7, 106, 30, 17],⟨areaIndex (2,7,8),true,(27547/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,4,9, false⟩,[13, 3, 8, 107, 13],⟨areaIndex (4,7,9),false,(2562/15625)⟩⟩, .regular ⟨.polynomial 49,[32, 116, 5],⟨areaIndex (2,4,5),true,(724309/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(724309/1000000)⟩, ⟨areaIndex (4,7,9),false,(2562/15625)⟩, ⟨areaIndex (2,7,8),true,(27547/125000)⟩,
   ⟨areaIndex (2,4,7),false,(5487/40000)⟩, ⟨areaIndex (3,4,7),false,(40583/250000)⟩, ⟨areaIndex (7,8,9),true,(178869/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(108957/500000)⟩, ⟨areaIndex (3,7,8),true,(119041/1000000)⟩, ⟨areaIndex (2,4,8),false,(116933/250000)⟩,
   ⟨areaIndex (1,4,8),false,(220219/500000)⟩, ⟨areaIndex (4,7,9),true,(129507/1000000)⟩, ⟨areaIndex (4,5,7),true,(94649/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 50,[91, 2, 109],⟨areaIndex (2,4,8),true,(432831/1000000)⟩⟩, .regular ⟨.polynomial 24,[118, 21, 108],⟨areaIndex (2,5,9),true,(84737/200000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 114, 13],⟨areaIndex (3,4,5),true,(399561/1000000)⟩⟩, .regular ⟨.polynomial 26,[15, 10, 112],⟨areaIndex (3,4,8),true,(41163/125000)⟩⟩,
   .regular ⟨.polynomial 51,[113, 14, 9],⟨areaIndex (4,8,9),true,(12543/31250)⟩⟩, .regular ⟨.polynomial 2,[46, 3, 124, 5, 29],⟨areaIndex (2,4,9),true,(240433/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[135, 17, 130, 6, 9],⟨areaIndex (1,4,5),true,(775811/1000000)⟩⟩, .regular ⟨.polynomial 53,[136, 116, 131, 6, 10],⟨areaIndex (1,4,8),true,(433341/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[17, 11, 137, 117, 132],⟨areaIndex (2,4,8),false,(443299/1000000)⟩⟩, .regular ⟨.polynomial 54,[138, 4, 1, 3, 0],⟨areaIndex (1,4,9),true,(84373/200000)⟩⟩,
   .regular ⟨.polynomial 55,[3, 123, 0, 7, 35],⟨areaIndex (1,3,4),true,(399933/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 120, 135, 7, 20],⟨areaIndex (3,4,7),true,(7699/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(7699/50000)⟩, ⟨areaIndex (1,3,4),true,(399933/1000000)⟩, ⟨areaIndex (1,4,9),true,(84373/200000)⟩,
   ⟨areaIndex (2,4,8),false,(443299/1000000)⟩, ⟨areaIndex (1,4,8),true,(433341/1000000)⟩, ⟨areaIndex (1,4,5),true,(775811/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(240433/1000000)⟩, ⟨areaIndex (4,8,9),true,(12543/31250)⟩, ⟨areaIndex (3,4,8),true,(41163/125000)⟩,
   ⟨areaIndex (3,4,5),true,(399561/1000000)⟩, ⟨areaIndex (2,5,9),true,(84737/200000)⟩, ⟨areaIndex (2,4,8),true,(432831/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 28,[21, 16, 136, 8, 121],⟨areaIndex (1,3,4),false,(439483/1000000)⟩⟩, .regular ⟨.polynomial 56,[137, 126, 3, 1, 14],⟨areaIndex (1,3,4),true,(89783/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(89783/200000)⟩, ⟨areaIndex (1,3,4),false,(439483/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (1,3,4)) (low := (89783/200000))
    (high := (439483/1000000)) hb10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmppmppStage0
