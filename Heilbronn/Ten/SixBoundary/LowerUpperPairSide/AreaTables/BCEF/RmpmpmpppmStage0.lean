module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmpmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((8251/62500),(635211/1000000)), ((13393/125000),(8009/20000)), ((259141/500000),(20287/25000)), ((607037/1000000),(907/1000)), ((34727/250000),(797363/1000000)), ((607037/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((15947/40000),(705863/1000000)), ((149733/1000000),(11401/25000)), ((142389/500000),(20287/25000)), ((45187/100000),(220129/250000)), ((84053/100000),(1)), ((82737/200000),(356973/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) true, Bracket.fact (4,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(50814571/100000000)⟩, ⟨areaIndex (3,4,9),false,(21981015499/50000000000)⟩, ⟨areaIndex (2,5,9),false,(212935840193/250000000000)⟩,
   ⟨areaIndex (2,4,5),false,(802910458671/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(475899887/500000000)⟩, ⟨areaIndex (2,3,4),false,(412905109/500000000)⟩,
   ⟨areaIndex (1,3,5),false,(123754451/125000000)⟩, ⟨areaIndex (1,2,9),false,(15714308433/31250000000)⟩, ⟨areaIndex (1,2,3),false,(39927047/62500000)⟩,
   ⟨areaIndex (0,3,5),false,(54249/62500)⟩, ⟨areaIndex (0,2,3),false,(21394058443/25000000000)⟩, ⟨areaIndex (0,1,3),false,(14880978101/20000000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(7066630573/20000000000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(43280500121/100000000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(607037/1000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(48767144473/200000000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(189105416961/500000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(22863956253/125000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (50814571/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (21981015499/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (212935840193/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (802910458671/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (475899887/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (412905109/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (123754451/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (15714308433/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (39927047/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (54249/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (21394058443/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (14880978101/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,9) false true
      [((-1),[2, 13]), ((-1),[5, 12]), ((1),[2, 5])] (7066630573/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (43280500121/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (607037/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (48767144473/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (189105416961/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (22863956253/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,1,3,4,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 7 0 2 3 4

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 7 0 2 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 7 2 3 5 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 9 2 4 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 7 3 4 5 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 8 1 3 5 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 8 2 3 5 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 9 0 3 5 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 9 0 1 2 3

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 9 1 2 3 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 8 9 2 3 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,2,7,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (1,2,3,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,3,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,5,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,5,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,5,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def terms29 : SignedPoly := [((117263/200000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((117263/200000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (1,2,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,2,9) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,3,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,4,5) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨7,1,2,3,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 1 3 2 4 5 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 1 7 2 3 4 5

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 1 7 2 3 4 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 1 8 2 3 4 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 5 1 3 4 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 5 1 3 4 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 5 1 3 7 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 3 5 1 2 7 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 3 5 1 4 8 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 4 8 1 2 3 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,2,7,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (2,3,5,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (1,3,4) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (3,4,9) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨1,2,3,7,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 35, 33],⟨areaIndex (2,3,7),false,(452833/1000000)⟩⟩, .regular ⟨.polynomial 1,[48, 35, 46, 37, 12],⟨areaIndex (1,2,5),true,(110747/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[31, 26, 30, 27, 5],⟨areaIndex (2,3,7),true,(112701/1000000)⟩⟩, .regular ⟨.polynomial 3,[46, 20, 41, 31, 12],⟨areaIndex (2,3,8),true,(114881/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 20, 38, 31, 8],⟨areaIndex (1,3,9),true,(17637/125000)⟩⟩, .regular ⟨.polynomial 5,[33, 23, 32, 25, 5],⟨areaIndex (2,3,4),true,(24879/62500)⟩⟩,
   .regular ⟨.polynomial 6,[51, 34, 45, 4, 12],⟨areaIndex (0,2,5),true,(241/2500)⟩⟩, .regular ⟨.polynomial 7,[33, 23, 30, 27, 11],⟨areaIndex (4,5,9),true,(58153/500000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 0, 39, 26, 8],⟨areaIndex (1,4,9),true,(33741/125000)⟩⟩, .regular ⟨.polynomial 9,[36, 1, 32, 27, 9],⟨areaIndex (2,4,9),true,(53821/250000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 54, 50, 45, 52, 43, 20],⟨areaIndex (1,4,7),true,(1039/10000)⟩⟩, .regular ⟨.polynomial 11,[39, 55, 50, 46, 4, 44, 21],⟨areaIndex (1,5,7),true,(116217/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(116217/1000000)⟩, ⟨areaIndex (1,4,7),true,(1039/10000)⟩, ⟨areaIndex (2,4,9),true,(53821/250000)⟩,
   ⟨areaIndex (1,4,9),true,(33741/125000)⟩, ⟨areaIndex (4,5,9),true,(58153/500000)⟩, ⟨areaIndex (0,2,5),true,(241/2500)⟩,
   ⟨areaIndex (2,3,4),true,(24879/62500)⟩, ⟨areaIndex (1,3,9),true,(17637/125000)⟩, ⟨areaIndex (2,3,8),true,(114881/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(112701/1000000)⟩, ⟨areaIndex (1,2,5),true,(110747/1000000)⟩, ⟨areaIndex (2,3,7),false,(452833/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[40, 42, 28, 47, 39, 0, 14],⟨areaIndex (1,3,7),true,(118929/1000000)⟩⟩, .regular ⟨.polynomial 13,[39, 43, 37, 4, 38, 44, 20],⟨areaIndex (4,5,7),true,(45391/250000)⟩⟩,
   .regular ⟨.polynomial 14,[34, 36, 30, 39, 32, 38, 13],⟨areaIndex (4,5,9),true,(66849/500000)⟩⟩, .regular ⟨.polynomial 15,[49, 27, 46, 34, 10, 28, 15],⟨areaIndex (1,4,8),true,(216133/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[44, 28, 39, 35, 43, 29, 16],⟨areaIndex (2,4,8),true,(208701/1000000)⟩⟩, .regular ⟨.polynomial 17,[56, 29, 34, 54, 55, 2, 18],⟨areaIndex (0,5,8),true,(138887/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[65, 33, 61, 48, 64, 40, 26],⟨areaIndex (0,7,9),true,(3809/40000)⟩⟩, .regular ⟨.polynomial 19,[47, 49, 53, 41, 17, 34, 27],⟨areaIndex (5,7,9),true,(51381/250000)⟩⟩,
   .regular ⟨.polynomial 20,[40, 41, 46, 34, 48, 32, 25],⟨areaIndex (5,8,9),true,(120049/1000000)⟩⟩, .regular ⟨.polynomial 21,[62, 2, 43],⟨areaIndex (0,2,9),true,(11249/40000)⟩⟩,
   .regular ⟨.polynomial 22,[57, 9, 19],⟨areaIndex (1,2,3),true,(32463/100000)⟩⟩, .regular ⟨.polynomial 23,[58, 12, 48],⟨areaIndex (1,2,4),true,(2899/10000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(2899/10000)⟩, ⟨areaIndex (1,2,3),true,(32463/100000)⟩, ⟨areaIndex (0,2,9),true,(11249/40000)⟩,
   ⟨areaIndex (5,8,9),true,(120049/1000000)⟩, ⟨areaIndex (5,7,9),true,(51381/250000)⟩, ⟨areaIndex (0,7,9),true,(3809/40000)⟩,
   ⟨areaIndex (0,5,8),true,(138887/1000000)⟩, ⟨areaIndex (2,4,8),true,(208701/1000000)⟩, ⟨areaIndex (1,4,8),true,(216133/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(66849/500000)⟩, ⟨areaIndex (4,5,7),true,(45391/250000)⟩, ⟨areaIndex (1,3,7),true,(118929/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[56, 8, 43],⟨areaIndex (1,3,4),true,(402133/1000000)⟩⟩, .regular ⟨.polynomial 25,[21, 8, 44],⟨areaIndex (2,3,4),true,(208291/500000)⟩⟩,
   .regular ⟨.polynomial 26,[51, 50, 12],⟨areaIndex (2,4,5),true,(91891/250000)⟩⟩, .regular ⟨.polynomial 27,[51, 49, 7],⟨areaIndex (2,5,9),true,(97881/250000)⟩⟩,
   .regular ⟨.polynomial 28,[45, 42, 7],⟨areaIndex (3,5,9),true,(306049/1000000)⟩⟩, .regular ⟨.polynomial 29,[47],⟨areaIndex (4,5,9),false,(61463/200000)⟩⟩,
   .regular ⟨.polynomial 30,[50],⟨areaIndex (3,5,9),false,(98663/200000)⟩⟩, .regular ⟨.polynomial 31,[8],⟨areaIndex (1,2,5),true,(32463/100000)⟩⟩,
   .regular ⟨.polynomial 32,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 33,[7],⟨areaIndex (2,4,5),false,(291709/500000)⟩⟩,
   .regular ⟨.polynomial 33,[7],⟨areaIndex (2,3,4),false,(158109/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[44, 52, 17, 73, 13, 62, 7],⟨areaIndex (2,8,9),true,(2268/15625)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(2268/15625)⟩, ⟨areaIndex (2,3,4),false,(158109/250000)⟩, ⟨areaIndex (2,4,5),false,(291709/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(32463/100000)⟩, ⟨areaIndex (3,5,9),false,(98663/200000)⟩,
   ⟨areaIndex (4,5,9),false,(61463/200000)⟩, ⟨areaIndex (3,5,9),true,(306049/1000000)⟩, ⟨areaIndex (2,5,9),true,(97881/250000)⟩,
   ⟨areaIndex (2,4,5),true,(91891/250000)⟩, ⟨areaIndex (2,3,4),true,(208291/500000)⟩, ⟨areaIndex (1,3,4),true,(402133/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[43, 58, 66, 71, 11, 10, 54],⟨areaIndex (3,4,7),true,(327217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[44, 59, 67, 72, 71, 65, 8],⟨areaIndex (3,5,7),true,(433463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[45, 60, 68, 73, 70, 34, 52],⟨areaIndex (3,7,8),true,(48523/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[6, 1, 63, 36, 7, 73],⟨areaIndex (1,5,7),true,(108693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[7, 2, 64, 37, 13, 60],⟨areaIndex (4,5,7),true,(185197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[7, 0, 65, 66, 17, 9],⟨areaIndex (1,2,7),true,(97959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,3, false⟩,[8, 1, 66, 67, 50, 17, 76],⟨areaIndex (1,3,7),false,(274299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 2, 67, 68, 17, 71],⟨areaIndex (2,3,7),true,(22129/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[10, 3, 68, 69, 34, 16],⟨areaIndex (2,7,9),true,(12091/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 4, 69, 70, 12, 65],⟨areaIndex (3,5,7),false,(301507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 5, 70, 71, 73, 64, 17],⟨areaIndex (3,7,9),true,(15661/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[13, 6, 71, 72, 49, 32],⟨areaIndex (5,7,9),false,(558887/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(558887/1000000)⟩, ⟨areaIndex (3,7,9),true,(15661/100000)⟩, ⟨areaIndex (3,5,7),false,(301507/500000)⟩,
   ⟨areaIndex (2,7,9),true,(12091/125000)⟩, ⟨areaIndex (2,3,7),true,(22129/125000)⟩, ⟨areaIndex (1,3,7),false,(274299/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(97959/1000000)⟩, ⟨areaIndex (4,5,7),true,(185197/1000000)⟩, ⟨areaIndex (1,5,7),true,(108693/500000)⟩,
   ⟨areaIndex (3,7,8),true,(48523/500000)⟩, ⟨areaIndex (3,5,7),true,(433463/1000000)⟩, ⟨areaIndex (3,4,7),true,(327217/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[49, 60, 62, 67, 4, 73, 3],⟨areaIndex (2,7,8),true,(22313/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[50, 61, 63, 68, 11, 8, 29],⟨areaIndex (5,7,8),true,(7563/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 0, 11, 67, 78, 6],⟨areaIndex (2,3,8),true,(138991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[5, 1, 12, 68, 16, 24, 76],⟨areaIndex (2,4,8),false,(359621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,7, false⟩,[21, 31, 66, 69, 39, 12, 82],⟨areaIndex (1,7,8),true,(122759/1000000)⟩⟩, .regular ⟨.polynomial 34,[4, 14],⟨areaIndex (2,3,5),true,(715461/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[12, 41, 10],⟨areaIndex (1,2,3),true,(1231/3125)⟩⟩, .regular ⟨.polynomial 35,[13, 2, 6],⟨areaIndex (1,2,8),true,(332283/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 86, 11],⟨areaIndex (1,2,9),true,(287687/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 40, 76],⟨areaIndex (2,3,4),true,(110173/250000)⟩⟩,
   .regular ⟨.polynomial 38,[83, 82, 17],⟨areaIndex (2,4,5),true,(371197/1000000)⟩⟩, .regular ⟨.polynomial 39,[4, 0, 27, 1, 26],⟨areaIndex (1,2,4),true,(63789/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(63789/200000)⟩, ⟨areaIndex (2,4,5),true,(371197/1000000)⟩, ⟨areaIndex (2,3,4),true,(110173/250000)⟩,
   ⟨areaIndex (1,2,9),true,(287687/1000000)⟩, ⟨areaIndex (1,2,8),true,(332283/1000000)⟩, ⟨areaIndex (1,2,3),true,(1231/3125)⟩,
   ⟨areaIndex (2,3,5),true,(715461/1000000)⟩, ⟨areaIndex (1,7,8),true,(122759/1000000)⟩, ⟨areaIndex (2,4,8),false,(359621/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(138991/1000000)⟩, ⟨areaIndex (5,7,8),true,(7563/31250)⟩, ⟨areaIndex (2,7,8),true,(22313/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[0, 87, 3, 2, 68],⟨areaIndex (2,4,9),true,(244889/1000000)⟩⟩, .regular ⟨.polynomial 41,[6, 85, 29, 17, 28],⟨areaIndex (1,2,7),true,(103753/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 86, 8, 87, 28],⟨areaIndex (2,3,7),true,(184297/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 81, 38, 90, 28],⟨areaIndex (1,3,9),true,(14557/62500)⟩⟩,
   .regular ⟨.polynomial 5,[10, 82, 91, 84, 29],⟨areaIndex (3,5,9),true,(164651/500000)⟩⟩, .regular ⟨.polynomial 43,[11, 26, 2, 82, 19],⟨areaIndex (2,3,8),true,(28713/200000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 84, 5, 86, 31],⟨areaIndex (4,5,9),true,(39953/200000)⟩⟩, .regular ⟨.polynomial 45,[5, 20, 97, 4, 24],⟨areaIndex (2,7,9),true,(60861/500000)⟩⟩,
   .regular ⟨.polynomial 46,[28, 21, 98, 30, 20],⟨areaIndex (1,3,7),true,(33261/250000)⟩⟩, .regular ⟨.polynomial 47,[10, 0, 93, 44, 94, 103, 77],⟨areaIndex (4,5,7),true,(112109/500000)⟩⟩,
   .regular ⟨.polynomial 48,[12, 30, 90, 8, 11, 1, 37],⟨areaIndex (1,4,7),true,(17071/100000)⟩⟩, .regular ⟨.polynomial 49,[13, 101, 89, 9, 98, 0, 28],⟨areaIndex (2,4,9),true,(39103/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(39103/125000)⟩, ⟨areaIndex (1,4,7),true,(17071/100000)⟩, ⟨areaIndex (4,5,7),true,(112109/500000)⟩,
   ⟨areaIndex (1,3,7),true,(33261/250000)⟩, ⟨areaIndex (2,7,9),true,(60861/500000)⟩, ⟨areaIndex (4,5,9),true,(39953/200000)⟩,
   ⟨areaIndex (2,3,8),true,(28713/200000)⟩, ⟨areaIndex (3,5,9),true,(164651/500000)⟩, ⟨areaIndex (1,3,9),true,(14557/62500)⟩,
   ⟨areaIndex (2,3,7),true,(184297/1000000)⟩, ⟨areaIndex (1,2,7),true,(103753/1000000)⟩, ⟨areaIndex (2,4,9),true,(244889/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 12,[18, 102, 7, 10, 99, 32, 29],⟨areaIndex (2,5,9),true,(88167/200000)⟩⟩, .regular ⟨.polynomial 12,[19, 103, 8, 11, 100, 33, 75],⟨areaIndex (1,3,7),true,(8873/62500)⟩⟩,
   .regular ⟨.polynomial 50,[92, 18, 2, 106, 101, 58, 39],⟨areaIndex (1,8,9),true,(22437/100000)⟩⟩, .regular ⟨.polynomial 51,[50, 99, 38, 43, 1, 16, 42],⟨areaIndex (1,4,7),true,(4329/20000)⟩⟩,
   .regular ⟨.polynomial 52,[51, 3, 94, 44, 12, 17, 43],⟨areaIndex (1,4,9),true,(39063/100000)⟩⟩, .regular ⟨.polynomial 53,[30, 45, 107, 23, 13, 101, 79],⟨areaIndex (1,3,7),true,(4081/25000)⟩⟩,
   .regular ⟨.polynomial 53,[31, 46, 108, 24, 14, 102, 35],⟨areaIndex (2,5,9),true,(63361/125000)⟩⟩, .regular ⟨.polynomial 14,[99, 11, 14, 104, 97, 103, 49],⟨areaIndex (2,3,7),true,(5523/25000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 15, 12, 114, 110, 26, 34],⟨areaIndex (1,2,9),true,(57907/200000)⟩⟩, .regular ⟨.polynomial 55,[93, 115, 6, 101, 4, 98, 50],⟨areaIndex (1,4,8),true,(230379/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[27, 94, 109, 0, 1, 101, 30],⟨areaIndex (1,3,9),true,(118161/500000)⟩⟩, .regular ⟨.polynomial 15,[117, 95, 114, 102, 0, 96, 52],⟨areaIndex (1,4,8),true,(240583/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(240583/1000000)⟩, ⟨areaIndex (1,3,9),true,(118161/500000)⟩, ⟨areaIndex (1,4,8),true,(230379/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(57907/200000)⟩, ⟨areaIndex (2,3,7),true,(5523/25000)⟩, ⟨areaIndex (2,5,9),true,(63361/125000)⟩,
   ⟨areaIndex (1,3,7),true,(4081/25000)⟩, ⟨areaIndex (1,4,9),true,(39063/100000)⟩, ⟨areaIndex (1,4,7),true,(4329/20000)⟩,
   ⟨areaIndex (1,8,9),true,(22437/100000)⟩, ⟨areaIndex (1,3,7),true,(8873/62500)⟩, ⟨areaIndex (2,5,9),true,(88167/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 16,[30, 96, 5, 103, 111, 97, 53],⟨areaIndex (2,4,8),true,(24797/100000)⟩⟩, .regular ⟨.polynomial 19,[31, 115, 119, 17, 53, 38, 93],⟨areaIndex (5,7,9),true,(149701/500000)⟩⟩,
   .regular ⟨.polynomial 20,[106, 50, 27, 100, 32, 98, 51],⟨areaIndex (5,8,9),true,(90569/500000)⟩⟩, .regular ⟨.polynomial 22,[25, 9, 7],⟨areaIndex (1,2,3),true,(487913/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[26, 12, 113],⟨areaIndex (1,2,4),true,(413203/1000000)⟩⟩, .regular ⟨.polynomial 57,[27, 119, 21],⟨areaIndex (1,2,9),true,(12739/40000)⟩⟩,
   .regular ⟨.polynomial 24,[122, 6, 109],⟨areaIndex (1,3,4),true,(426583/1000000)⟩⟩, .regular ⟨.polynomial 25,[25, 6, 110],⟨areaIndex (2,3,4),true,(96907/200000)⟩⟩,
   .regular ⟨.polynomial 58,[12, 116, 54],⟨areaIndex (2,3,5),true,(747383/1000000)⟩⟩, .regular ⟨.polynomial 26,[118, 117, 23],⟨areaIndex (2,4,5),true,(205109/500000)⟩⟩,
   .regular ⟨.polynomial 28,[111, 108, 7],⟨areaIndex (3,5,9),true,(183569/500000)⟩⟩, .regular ⟨.polynomial 29,[28],⟨areaIndex (3,4,9),false,(7731/20000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(7731/20000)⟩, ⟨areaIndex (3,5,9),true,(183569/500000)⟩, ⟨areaIndex (2,4,5),true,(205109/500000)⟩,
   ⟨areaIndex (2,3,5),true,(747383/1000000)⟩, ⟨areaIndex (2,3,4),true,(96907/200000)⟩, ⟨areaIndex (1,3,4),true,(426583/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(12739/40000)⟩, ⟨areaIndex (1,2,4),true,(413203/1000000)⟩, ⟨areaIndex (1,2,3),true,(487913/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(90569/500000)⟩, ⟨areaIndex (5,7,9),true,(149701/500000)⟩, ⟨areaIndex (2,4,8),true,(24797/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 30,[1],⟨areaIndex (3,4,5),false,(219177/1000000)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (1,2,5),true,(487913/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[6],⟨areaIndex (2,4,5),false,(103093/200000)⟩⟩, .regular ⟨.polynomial 33,[5],⟨areaIndex (2,3,4),false,(294891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,9, false⟩,[108, 20, 22, 38, 10, 127],⟨areaIndex (2,7,9),true,(62619/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[108, 0, 131, 39, 10, 9, 119],⟨areaIndex (3,4,7),true,(44221/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[109, 1, 132, 40, 136, 9, 7],⟨areaIndex (3,5,7),true,(497209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[110, 2, 133, 41, 135, 37, 117],⟨areaIndex (3,7,8),true,(102351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[4, 123, 19, 38, 15, 13],⟨areaIndex (1,4,8),true,(24451/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,7, false⟩,[5, 124, 20, 39, 130, 3],⟨areaIndex (4,7,8),true,(40851/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[73, 3, 130, 26, 18, 8],⟨areaIndex (1,2,7),true,(16887/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[74, 4, 131, 27, 13, 127],⟨areaIndex (4,5,7),true,(234413/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(234413/1000000)⟩, ⟨areaIndex (1,2,7),true,(16887/100000)⟩, ⟨areaIndex (4,7,8),true,(40851/250000)⟩,
   ⟨areaIndex (1,4,8),true,(24451/100000)⟩, ⟨areaIndex (3,7,8),true,(102351/1000000)⟩, ⟨areaIndex (3,5,7),true,(497209/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(44221/125000)⟩, ⟨areaIndex (2,7,9),true,(62619/500000)⟩, ⟨areaIndex (2,3,4),false,(294891/500000)⟩,
   ⟨areaIndex (2,4,5),false,(103093/200000)⟩, ⟨areaIndex (1,2,5),true,(487913/1000000)⟩, ⟨areaIndex (3,4,5),false,(219177/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,3, false⟩,[9, 0, 132, 133, 116, 17, 142],⟨areaIndex (1,3,7),false,(27729/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 1, 133, 134, 17, 16],⟨areaIndex (2,3,7),true,(111131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 2, 134, 135, 10, 13],⟨areaIndex (3,4,7),false,(41651/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 3, 135, 136, 78, 131],⟨areaIndex (3,5,7),false,(28147/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[13, 4, 136, 137, 139, 130, 17],⟨areaIndex (3,7,9),true,(176017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, false⟩,[2, 7, 9, 132, 13, 138],⟨areaIndex (2,4,8),false,(146199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,9, true⟩,[3, 8, 10, 133, 132, 1],⟨areaIndex (3,8,9),true,(107861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[19, 127, 0, 134, 12, 7, 29],⟨areaIndex (5,7,8),true,(156637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 0, 12, 133, 23, 6],⟨areaIndex (2,3,8),true,(43151/250000)⟩⟩, .regular ⟨.polynomial 0,[10, 39, 7],⟨areaIndex (1,2,3),true,(138593/250000)⟩⟩,
   .regular ⟨.polynomial 59,[150, 13, 137],⟨areaIndex (1,3,4),true,(43051/100000)⟩⟩, .regular ⟨.polynomial 37,[2, 34, 138],⟨areaIndex (2,3,4),true,(256787/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(256787/500000)⟩, ⟨areaIndex (1,3,4),true,(43051/100000)⟩, ⟨areaIndex (1,2,3),true,(138593/250000)⟩,
   ⟨areaIndex (2,3,8),true,(43151/250000)⟩, ⟨areaIndex (5,7,8),true,(156637/500000)⟩, ⟨areaIndex (3,8,9),true,(107861/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(146199/500000)⟩, ⟨areaIndex (3,7,9),true,(176017/1000000)⟩, ⟨areaIndex (3,5,7),false,(28147/50000)⟩,
   ⟨areaIndex (3,4,7),false,(41651/100000)⟩, ⟨areaIndex (2,3,7),true,(111131/500000)⟩, ⟨areaIndex (1,3,7),false,(27729/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[145, 144, 12],⟨areaIndex (2,4,5),true,(420413/1000000)⟩⟩, .regular ⟨.polynomial 60,[140, 6, 133],⟨areaIndex (3,4,9),true,(293861/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[4, 152, 15, 39, 13],⟨areaIndex (1,2,9),true,(412313/1000000)⟩⟩, .regular ⟨.polynomial 61,[130, 14, 5, 153, 16],⟨areaIndex (1,3,9),false,(5551/15625)⟩⟩,
   .regular ⟨.polynomial 39,[6, 3, 26, 4, 91],⟨areaIndex (1,2,4),true,(106647/200000)⟩⟩, .regular ⟨.polynomial 40,[0, 152, 2, 5, 133],⟨areaIndex (2,4,9),true,(51137/125000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 4, 7, 153, 2],⟨areaIndex (2,3,4),true,(571253/1000000)⟩⟩, .regular ⟨.polynomial 42,[3, 27, 8, 154, 9],⟨areaIndex (3,4,9),false,(61147/200000)⟩⟩,
   .regular ⟨.polynomial 62,[1, 140, 2, 147, 0],⟨areaIndex (2,4,8),true,(298207/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(298207/1000000)⟩, ⟨areaIndex (3,4,9),false,(61147/200000)⟩, ⟨areaIndex (2,3,4),true,(571253/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(51137/125000)⟩, ⟨areaIndex (1,2,4),true,(106647/200000)⟩, ⟨areaIndex (1,3,9),false,(5551/15625)⟩,
   ⟨areaIndex (1,2,9),true,(412313/1000000)⟩, ⟨areaIndex (3,4,9),true,(293861/1000000)⟩, ⟨areaIndex (2,4,5),true,(420413/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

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
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  exact false_of_endpoints (l := 0) (u := 15)
    (index := areaIndex (2,4,8)) (low := (298207/1000000))
    (high := (146199/500000)) hb11
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpppmStage0
