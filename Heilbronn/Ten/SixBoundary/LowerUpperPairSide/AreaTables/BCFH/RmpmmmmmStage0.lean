module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((122793/1000000),(178449/250000)), ((53009/500000),(64979/200000)), ((292037/500000),(863257/1000000)), ((15157/25000),(802843/1000000)), ((292037/500000),(863257/1000000)), ((606259/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((89653/250000),(2327/3125)), ((61407/500000),(29343/62500)), ((280493/1000000),(744771/1000000)), ((699123/1000000),(907/1000)), ((190847/250000),(1)), ((61399/500000),(578489/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(9843/25000)⟩, ⟨areaIndex (1,4,9),false,(52204854957/62500000000)⟩, ⟨areaIndex (1,2,7),false,(22219663977/62500000000)⟩,
   ⟨areaIndex (1,2,4),false,(757239/1000000)⟩, ⟨areaIndex (1,2,3),false,(607944030477/1000000000000)⟩, ⟨areaIndex (0,4,9),false,(87720407963/100000000000)⟩,
   ⟨areaIndex (0,2,4),false,(863257/1000000)⟩, ⟨areaIndex (0,1,2),false,(135128542311/250000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(303135632777/500000000000)⟩, ⟨areaIndex (2,3,4),true,(136743/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(49480469063/125000000000)⟩, ⟨areaIndex (1,3,5),true,(303130613189/500000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,4),true,(20589991301/125000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,5) true (9843/25000) (by decide) (by decide +kernel) (by
        have hc := S.contact_caps.2.2.2.2.1
        have hb := (hbox 3).1
        norm_num [Box.lower,Box.upper,box,physical,pointAt,cloud,Bracket.eval,sgArea] at hb hc ⊢
        linarith only [hb,hc]),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (52204854957/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true false
      [((1),[2, 9]), ((-1),[1, 9])] (22219663977/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (757239/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (607944030477/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (87720407963/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (863257/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (135128542311/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (303135632777/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (136743/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (49480469063/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (303130613189/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (20589991301/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,2,4)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,2,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,2,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,4,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (3,4,5) 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,2,4,7,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨4,1,2,7,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨4,1,2,7,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨8,1,2,4,7⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨8,1,2,5,7⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 4 0 2 7 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 9 2 4 7 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 3 5 1 2 4 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 3 5 1 2 7 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 3 5 1 4 7 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 7 8 0 1 2 4

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,4,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,2,4,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 13],⟨areaIndex (4,7,8),false,(157389/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 32, 17],⟨areaIndex (0,4,7),false,(677257/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 30, 18],⟨areaIndex (1,4,7),false,(571239/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 26, 18],⟨areaIndex (1,2,8),false,(571239/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 27, 12],⟨areaIndex (1,8,9),false,(324639/500000)⟩⟩, .regular ⟨.polynomial 5,[5, 16, 15],⟨areaIndex (4,5,8),false,(5193/25000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 28, 39, 33, 9],⟨areaIndex (0,1,9),true,(105463/1000000)⟩⟩, .regular ⟨.polynomial 7,[36, 28, 34, 31, 8],⟨areaIndex (1,2,7),true,(54167/500000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 22, 40, 35, 11],⟨areaIndex (0,2,9),true,(19331/200000)⟩⟩, .regular ⟨.polynomial 9,[38, 27, 36, 29, 13],⟨areaIndex (2,4,9),true,(63541/500000)⟩⟩,
   .regular ⟨.polynomial 10,[39, 23, 2, 25, 6],⟨areaIndex (2,4,7),true,(130623/1000000)⟩⟩, .regular ⟨.polynomial 11,[44, 26, 43, 34, 14],⟨areaIndex (0,4,8),true,(105463/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(105463/1000000)⟩, ⟨areaIndex (2,4,7),true,(130623/1000000)⟩, ⟨areaIndex (2,4,9),true,(63541/500000)⟩,
   ⟨areaIndex (0,2,9),true,(19331/200000)⟩, ⟨areaIndex (1,2,7),true,(54167/500000)⟩, ⟨areaIndex (0,1,9),true,(105463/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(5193/25000)⟩, ⟨areaIndex (1,8,9),false,(324639/500000)⟩, ⟨areaIndex (1,2,8),false,(571239/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(571239/1000000)⟩, ⟨areaIndex (0,4,7),false,(677257/1000000)⟩, ⟨areaIndex (4,7,8),false,(157389/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 21, 0, 1, 10],⟨areaIndex (2,4,8),true,(115639/1000000)⟩⟩, .regular ⟨.polynomial 13,[38, 0, 36, 30, 16],⟨areaIndex (4,5,8),true,(145683/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[17, 8, 37, 31, 39],⟨areaIndex (2,4,8),false,(117157/500000)⟩⟩, .regular ⟨.polynomial 14,[44, 24, 38, 4, 0],⟨areaIndex (1,4,7),true,(65459/200000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 25, 39, 5, 13],⟨areaIndex (2,4,8),true,(134251/1000000)⟩⟩, .regular ⟨.polynomial 15,[1, 7, 39, 6, 20],⟨areaIndex (4,7,9),true,(174641/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[44, 4, 43, 28, 18],⟨areaIndex (1,5,8),true,(79457/250000)⟩⟩, .regular ⟨.polynomial 17,[38, 5, 36, 29, 19],⟨areaIndex (2,5,8),true,(388259/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[43, 0, 1, 3, 14],⟨areaIndex (1,2,8),true,(75849/200000)⟩⟩, .regular ⟨.polynomial 19,[0, 30, 44, 34, 6],⟨areaIndex (1,7,8),true,(37487/200000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 35, 0, 2, 18],⟨areaIndex (5,7,8),true,(179139/1000000)⟩⟩, .regular ⟨.polynomial 21,[46, 0, 4, 32, 17],⟨areaIndex (1,7,8),true,(222501/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(222501/1000000)⟩, ⟨areaIndex (5,7,8),true,(179139/1000000)⟩, ⟨areaIndex (1,7,8),true,(37487/200000)⟩,
   ⟨areaIndex (1,2,8),true,(75849/200000)⟩, ⟨areaIndex (2,5,8),true,(388259/1000000)⟩, ⟨areaIndex (1,5,8),true,(79457/250000)⟩,
   ⟨areaIndex (4,7,9),true,(174641/1000000)⟩, ⟨areaIndex (2,4,8),true,(134251/1000000)⟩, ⟨areaIndex (1,4,7),true,(65459/200000)⟩,
   ⟨areaIndex (2,4,8),false,(117157/500000)⟩, ⟨areaIndex (4,5,8),true,(145683/1000000)⟩, ⟨areaIndex (2,4,8),true,(115639/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[17, 6, 54, 46, 29],⟨areaIndex (1,7,9),true,(94573/1000000)⟩⟩, .regular ⟨.polynomial 23,[37, 58, 55, 54, 16, 9, 26],⟨areaIndex (0,2,7),true,(133483/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[35, 53, 39, 48, 9, 1, 21],⟨areaIndex (2,4,7),true,(132281/1000000)⟩⟩, .regular ⟨.polynomial 25,[23, 27, 10, 53, 50, 46, 56],⟨areaIndex (3,5,8),false,(62777/500000)⟩⟩,
   .regular ⟨.polynomial 25,[57, 38, 11, 54, 51, 47, 28],⟨areaIndex (1,2,8),true,(256929/500000)⟩⟩, .regular ⟨.polynomial 26,[42, 55, 5, 48, 31, 1, 25],⟨areaIndex (3,5,7),true,(64177/250000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 40, 39, 56, 53, 0, 30],⟨areaIndex (1,7,8),true,(5623/20000)⟩⟩, .regular ⟨.polynomial 28,[63, 0, 64, 44, 38, 30, 34],⟨areaIndex (0,7,8),true,(41389/250000)⟩⟩,
   .regular ⟨.polynomial 29,[20, 0, 41],⟨areaIndex (0,4,7),true,(364019/1000000)⟩⟩, .regular ⟨.polynomial 30,[36, 4, 56],⟨areaIndex (2,4,8),false,(150381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,8, true⟩,[40, 7, 1, 8, 22, 0],⟨areaIndex (4,7,8),false,(21981/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(21981/250000)⟩, ⟨areaIndex (2,4,8),false,(150381/1000000)⟩, ⟨areaIndex (0,4,7),true,(364019/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(41389/250000)⟩, ⟨areaIndex (1,7,8),true,(5623/20000)⟩, ⟨areaIndex (3,5,7),true,(64177/250000)⟩,
   ⟨areaIndex (1,2,8),true,(256929/500000)⟩, ⟨areaIndex (3,5,8),false,(62777/500000)⟩, ⟨areaIndex (2,4,7),true,(132281/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(133483/1000000)⟩, ⟨areaIndex (1,7,9),true,(94573/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  exact false_of_endpoints (l := 44) (u := 0)
    (index := areaIndex (4,7,8)) (low := (93/1000))
    (high := (21981/250000)) hb3
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmmmStage0
