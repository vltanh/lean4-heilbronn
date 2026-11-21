module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((138539/1000000),(699353/1000000)), ((53977/500000),(201211/500000)), ((467273/1000000),(881577/1000000)), ((151899/250000),(907/1000)), ((53977/500000),(156541/200000)), ((151899/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((424491/1000000),(170477/200000)), ((146909/1000000),(140433/250000)), ((100477/500000),(145587/200000)), ((360191/1000000),(111039/125000)), ((806377/1000000),(1)), ((60103/500000),(148559/250000))]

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) false,
   Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(202599359607/250000000000)⟩, ⟨areaIndex (2,4,9),false,(186561821321/250000000000)⟩, ⟨areaIndex (2,3,5),false,(956543611/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(119524519143/125000000000)⟩, ⟨areaIndex (1,4,9),false,(446023/500000)⟩, ⟨areaIndex (1,2,9),false,(114928659257/250000000000)⟩,
   ⟨areaIndex (0,4,9),false,(175162066153/200000000000)⟩, ⟨areaIndex (0,3,5),false,(861461/1000000)⟩, ⟨areaIndex (0,2,9),false,(650234664059/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(151899/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (202599359607/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (186561821321/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (956543611/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (119524519143/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (446023/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (114928659257/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (175162066153/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (861461/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (650234664059/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (151899/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,1,2,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,1,4,5,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 9 2 4 5 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 0 1 7 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 3 4 2 5 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 8 1 5 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 9 0 1 3 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 8 1 2 5 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,1,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (1,2,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,3,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,4,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (1,4,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,3,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,7,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-1),[(4,5,7),(1,4,7)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(1,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 1) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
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

def terms34 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,1,9) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,2,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,4,7) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,3,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,4,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,4,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (5,7,9) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 4 1 5 7 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 2 4 5 7 8 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 5 8 1 4 7 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,4,5,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (1,7,8,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (5,7,8,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (1,4,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (2,8,9) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨7,1,4,5,8⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (1,4,8,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (1,2,3) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 1 9 2 5 7 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 7 8 1 4 5 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (1,2,3,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,5,7,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (4,5,7,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 2 4 1 5 7 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,4,5,8)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨7,4,5,8,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨8,1,4,7,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (1,8,9) 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨7,1,2,5,8⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨7,1,2,5,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 5 7 1 2 4 8

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (4,5,7,9)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨1,4,5,7,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨8,1,5,7,9⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 1 9 4 5 7 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 2 4 1 7 8 9

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (1,4,5,8)

def clause78 : Clause := [(relation78.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hbox hs,
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 36, 32],⟨areaIndex (4,8,9),false,(260023/500000)⟩⟩, .regular ⟨.polynomial 1,[4, 34, 12],⟨areaIndex (1,5,7),false,(584197/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 28, 25],⟨areaIndex (5,7,9),false,(312199/500000)⟩⟩, .regular ⟨.polynomial 3,[55, 40, 53, 42, 6],⟨areaIndex (0,1,3),true,(10221/50000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 29, 52, 44, 12],⟨areaIndex (1,2,5),true,(1407/12500)⟩⟩, .regular ⟨.polynomial 5,[34, 28, 33, 30, 6],⟨areaIndex (2,5,7),true,(60629/500000)⟩⟩,
   .regular ⟨.polynomial 6,[35, 23, 31, 27, 8],⟨areaIndex (4,5,9),true,(94599/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 17, 32, 19, 4],⟨areaIndex (2,5,8),true,(121427/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[44, 30, 40, 35, 7],⟨areaIndex (1,2,8),true,(99787/1000000)⟩⟩, .regular ⟨.polynomial 9,[49, 20, 42, 34, 12],⟨areaIndex (2,7,9),true,(47317/500000)⟩⟩,
   .regular ⟨.polynomial 10,[45, 21, 43, 3, 13],⟨areaIndex (4,7,9),true,(13231/62500)⟩⟩, .regular ⟨.polynomial 11,[40, 44, 26, 51, 39, 45, 15],⟨areaIndex (2,5,7),true,(65263/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(65263/500000)⟩, ⟨areaIndex (4,7,9),true,(13231/62500)⟩, ⟨areaIndex (2,7,9),true,(47317/500000)⟩,
   ⟨areaIndex (1,2,8),true,(99787/1000000)⟩, ⟨areaIndex (2,5,8),true,(121427/1000000)⟩, ⟨areaIndex (4,5,9),true,(94599/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(60629/500000)⟩, ⟨areaIndex (1,2,5),true,(1407/12500)⟩, ⟨areaIndex (0,1,3),true,(10221/50000)⟩,
   ⟨areaIndex (5,7,9),false,(312199/500000)⟩, ⟨areaIndex (1,5,7),false,(584197/1000000)⟩, ⟨areaIndex (4,8,9),false,(260023/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[45, 61, 56, 54, 62, 40, 13],⟨areaIndex (0,1,7),true,(104309/1000000)⟩⟩, .regular ⟨.polynomial 13,[1, 32, 24, 44, 3, 34, 13],⟨areaIndex (3,4,7),true,(121891/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[25, 50, 47, 28, 48, 27, 12],⟨areaIndex (4,8,9),true,(169699/1000000)⟩⟩, .regular ⟨.polynomial 15,[11, 0, 62, 50, 66, 34, 21],⟨areaIndex (1,3,8),true,(61589/500000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 25, 50, 40, 56, 28, 16],⟨areaIndex (1,7,8),true,(1613/15625)⟩⟩, .regular ⟨.polynomial 17,[4, 61, 50],⟨areaIndex (0,1,9),true,(290309/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 54, 45],⟨areaIndex (1,2,4),true,(285787/1000000)⟩⟩, .regular ⟨.polynomial 19,[3, 55, 39],⟨areaIndex (1,3,4),true,(154589/500000)⟩⟩,
   .regular ⟨.polynomial 20,[56, 3, 33],⟨areaIndex (1,4,7),true,(18077/62500)⟩⟩, .regular ⟨.polynomial 21,[25, 54, 10],⟨areaIndex (1,4,7),false,(11747/20000)⟩⟩,
   .regular ⟨.polynomial 22,[52, 50, 8],⟨areaIndex (2,3,4),true,(307891/1000000)⟩⟩, .regular ⟨.polynomial 23,[50, 15, 37],⟨areaIndex (2,4,5),true,(307427/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(307427/1000000)⟩, ⟨areaIndex (2,3,4),true,(307891/1000000)⟩, ⟨areaIndex (1,4,7),false,(11747/20000)⟩,
   ⟨areaIndex (1,4,7),true,(18077/62500)⟩, ⟨areaIndex (1,3,4),true,(154589/500000)⟩, ⟨areaIndex (1,2,4),true,(285787/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(290309/1000000)⟩, ⟨areaIndex (1,7,8),true,(1613/15625)⟩, ⟨areaIndex (1,3,8),true,(61589/500000)⟩,
   ⟨areaIndex (4,8,9),true,(169699/1000000)⟩, ⟨areaIndex (3,4,7),true,(121891/1000000)⟩, ⟨areaIndex (0,1,7),true,(104309/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[52, 14, 13],⟨areaIndex (2,4,9),true,(39933/100000)⟩⟩, .regular ⟨.polynomial 25,[13, 25, 15],⟨areaIndex (5,7,9),false,(292619/500000)⟩⟩,
   .regular ⟨.polynomial 26,[50, 16, 35],⟨areaIndex (2,8,9),true,(140317/500000)⟩⟩, .regular ⟨.polynomial 27,[23],⟨areaIndex (0,3,4),false,(39779/50000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (2,4,9),false,(692573/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,4,5),false,(60067/100000)⟩⟩,
   .regular ⟨.polynomial 29,[55],⟨areaIndex (4,5,9),false,(153/500)⟩⟩, .support 30 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [46, 9] ⟨areaIndex (1,4,5),true,(118813/1000000)⟩,
   .support 31 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [47, 6] ⟨areaIndex (4,5,9),true,(119389/1000000)⟩, .regular ⟨.polynomial 32,[76],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 33,[10],⟨areaIndex (2,3,4),false,(692573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[7, 55, 81, 82, 22, 73, 14],⟨areaIndex (1,7,8),true,(5863/50000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(5863/50000)⟩, ⟨areaIndex (2,3,4),false,(692573/1000000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (4,5,9),true,(119389/1000000)⟩, ⟨areaIndex (1,4,5),true,(118813/1000000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩,
   ⟨areaIndex (2,4,5),false,(60067/100000)⟩, ⟨areaIndex (2,4,9),false,(692573/1000000)⟩, ⟨areaIndex (0,3,4),false,(39779/50000)⟩,
   ⟨areaIndex (2,8,9),true,(140317/500000)⟩, ⟨areaIndex (5,7,9),false,(292619/500000)⟩, ⟨areaIndex (2,4,9),true,(39933/100000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[8, 56, 82, 83, 18, 73, 71],⟨areaIndex (1,8,9),true,(328833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[44, 55, 82, 84, 81, 53, 48],⟨areaIndex (7,8,9),true,(113079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,5, true⟩,[42, 27, 71, 17, 6, 72],⟨areaIndex (1,5,7),true,(47481/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,5,9, false⟩,[43, 28, 72, 18, 42, 6],⟨areaIndex (5,7,9),false,(53403/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,9, true⟩,[44, 25, 3, 76, 45, 11],⟨areaIndex (2,8,9),false,(72009/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,4, false⟩,[44, 52, 74, 2, 9, 45],⟨areaIndex (1,4,7),false,(66681/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[45, 53, 75, 3, 22, 63, 61],⟨areaIndex (3,4,7),true,(39019/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,9, true⟩,[46, 54, 76, 4, 78, 10],⟨areaIndex (4,7,9),true,(214107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[9, 1, 72, 74, 15, 63],⟨areaIndex (4,7,9),false,(98817/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[16, 1, 35, 73, 21, 70],⟨areaIndex (2,5,7),true,(67599/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[17, 2, 36, 74, 16, 15],⟨areaIndex (4,5,7),false,(19161/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[47, 58, 37, 1, 24, 68, 66],⟨areaIndex (3,4,7),true,(166981/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(166981/1000000)⟩, ⟨areaIndex (4,5,7),false,(19161/40000)⟩, ⟨areaIndex (2,5,7),true,(67599/500000)⟩,
   ⟨areaIndex (4,7,9),false,(98817/200000)⟩, ⟨areaIndex (4,7,9),true,(214107/1000000)⟩, ⟨areaIndex (3,4,7),true,(39019/250000)⟩,
   ⟨areaIndex (1,4,7),false,(66681/125000)⟩, ⟨areaIndex (2,8,9),false,(72009/125000)⟩, ⟨areaIndex (5,7,9),false,(53403/100000)⟩,
   ⟨areaIndex (1,5,7),true,(47481/200000)⟩, ⟨areaIndex (7,8,9),true,(113079/1000000)⟩, ⟨areaIndex (1,8,9),true,(328833/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[48, 58, 21, 40, 101, 100, 30],⟨areaIndex (0,1,8),true,(30641/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[49, 59, 22, 41, 26, 70, 68],⟨areaIndex (3,4,8),true,(5883/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[9, 12, 40, 74, 103, 1, 32],⟨areaIndex (0,1,7),true,(129709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 63, 64, 65, 32, 17, 92],⟨areaIndex (1,2,8),true,(166539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,1, false⟩,[12, 14, 62, 64, 104, 1, 34],⟨areaIndex (0,1,8),true,(133753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[13, 15, 63, 65, 7, 78],⟨areaIndex (2,5,8),true,(72201/500000)⟩⟩,
   .regular ⟨.polynomial 34,[67, 16],⟨areaIndex (1,4,9),true,(712929/1000000)⟩⟩, .regular ⟨.polynomial 35,[19, 67],⟨areaIndex (1,5,9),true,(71711/100000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 100, 89],⟨areaIndex (0,1,9),true,(315709/1000000)⟩⟩, .regular ⟨.polynomial 37,[5, 93, 84],⟨areaIndex (1,2,4),true,(352539/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[94, 22, 71],⟨areaIndex (1,4,7),true,(15163/50000)⟩⟩, .regular ⟨.polynomial 39,[89, 87, 11],⟨areaIndex (2,3,4),true,(352981/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(352981/1000000)⟩, ⟨areaIndex (1,4,7),true,(15163/50000)⟩, ⟨areaIndex (1,2,4),true,(352539/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(315709/1000000)⟩, ⟨areaIndex (1,5,9),true,(71711/100000)⟩, ⟨areaIndex (1,4,9),true,(712929/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(72201/500000)⟩, ⟨areaIndex (0,1,8),true,(133753/1000000)⟩, ⟨areaIndex (1,2,8),true,(166539/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(129709/1000000)⟩, ⟨areaIndex (3,4,8),true,(5883/50000)⟩, ⟨areaIndex (0,1,8),true,(30641/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[87, 6, 74],⟨areaIndex (2,4,5),true,(165201/500000)⟩⟩, .regular ⟨.polynomial 41,[89, 51, 17],⟨areaIndex (2,4,9),true,(401741/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[74, 72, 24],⟨areaIndex (5,7,9),true,(299079/1000000)⟩⟩, .regular ⟨.polynomial 3,[115, 100, 6, 102, 66],⟨areaIndex (0,1,3),true,(113873/500000)⟩⟩,
   .regular ⟨.polynomial 5,[3, 54, 92, 89, 35],⟨areaIndex (2,5,7),true,(69169/500000)⟩⟩, .regular ⟨.polynomial 7,[0, 75, 90, 77, 25],⟨areaIndex (2,5,8),true,(144949/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[106, 3, 99, 91, 69],⟨areaIndex (2,7,9),true,(96587/1000000)⟩⟩, .regular ⟨.polynomial 10,[12, 4, 100, 34, 70],⟨areaIndex (4,7,9),true,(234601/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 10, 101, 7, 12, 96, 39],⟨areaIndex (1,5,7),true,(292901/1000000)⟩⟩, .regular ⟨.polynomial 44,[81, 7, 79, 97, 6, 96, 39],⟨areaIndex (7,8,9),true,(15363/125000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 106, 103, 84, 14, 83, 68],⟨areaIndex (4,8,9),true,(88287/500000)⟩⟩, .regular ⟨.polynomial 15,[7, 0, 118, 16, 18, 90, 77],⟨areaIndex (1,3,8),true,(135823/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(135823/1000000)⟩, ⟨areaIndex (4,8,9),true,(88287/500000)⟩, ⟨areaIndex (7,8,9),true,(15363/125000)⟩,
   ⟨areaIndex (1,5,7),true,(292901/1000000)⟩, ⟨areaIndex (4,7,9),true,(234601/1000000)⟩, ⟨areaIndex (2,7,9),true,(96587/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(144949/1000000)⟩, ⟨areaIndex (2,5,7),true,(69169/500000)⟩, ⟨areaIndex (0,1,3),true,(113873/500000)⟩,
   ⟨areaIndex (5,7,9),true,(299079/1000000)⟩, ⟨areaIndex (2,4,9),true,(401741/1000000)⟩, ⟨areaIndex (2,4,5),true,(165201/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[13, 82, 105, 86, 17, 84, 27],⟨areaIndex (1,5,8),true,(208779/1000000)⟩⟩, .regular ⟨.polynomial 16,[39, 3, 17, 97, 113, 85, 73],⟨areaIndex (1,7,8),true,(135279/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[2, 110, 24],⟨areaIndex (1,3,4),true,(346483/1000000)⟩⟩, .regular ⟨.polynomial 46,[20, 78, 44],⟨areaIndex (1,4,5),false,(137317/250000)⟩⟩,
   .regular ⟨.polynomial 20,[112, 2, 89],⟨areaIndex (1,4,7),true,(321279/1000000)⟩⟩, .regular ⟨.polynomial 47,[3, 110, 7],⟨areaIndex (1,8,9),true,(351183/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[105, 12, 92],⟨areaIndex (2,4,5),true,(330949/1000000)⟩⟩, .regular ⟨.polynomial 24,[107, 12, 11],⟨areaIndex (2,4,9),true,(106047/250000)⟩⟩,
   .regular ⟨.polynomial 48,[92, 90, 10],⟨areaIndex (5,7,9),true,(38613/125000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (2,4,9),false,(669051/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[2],⟨areaIndex (2,4,5),false,(143953/250000)⟩⟩, .support 30 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [98, 41] ⟨areaIndex (1,4,5),true,(66757/500000)⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(66757/500000)⟩, ⟨areaIndex (2,4,5),false,(143953/250000)⟩, ⟨areaIndex (2,4,9),false,(669051/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(38613/125000)⟩, ⟨areaIndex (2,4,9),true,(106047/250000)⟩, ⟨areaIndex (2,4,5),true,(330949/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(351183/1000000)⟩, ⟨areaIndex (1,4,7),true,(321279/1000000)⟩, ⟨areaIndex (1,4,5),false,(137317/250000)⟩,
   ⟨areaIndex (1,3,4),true,(346483/1000000)⟩, ⟨areaIndex (1,7,8),true,(135279/1000000)⟩, ⟨areaIndex (1,5,8),true,(208779/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.support 31 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [99, 44] ⟨areaIndex (4,5,9),true,(26671/200000)⟩, .regular ⟨.polynomial 33,[6],⟨areaIndex (2,3,4),false,(669051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,4,5, true⟩,[90, 18, 119, 9, 10, 55],⟨areaIndex (4,5,7),false,(404389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,5,9, false⟩,[91, 19, 120, 10, 90, 2],⟨areaIndex (5,7,9),false,(498223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,9, true⟩,[92, 17, 10, 124, 93, 6],⟨areaIndex (2,8,9),false,(557863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,4, false⟩,[92, 8, 122, 20, 5, 93],⟨areaIndex (1,4,7),false,(12603/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[93, 9, 123, 21, 93],⟨areaIndex (1,5,7),false,(554293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[94, 10, 124, 22, 131, 116],⟨areaIndex (2,7,9),true,(48771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[95, 11, 125, 23, 17, 113, 111],⟨areaIndex (3,4,7),true,(21861/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,9, true⟩,[96, 12, 126, 24, 38, 8],⟨areaIndex (4,7,9),true,(48657/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[8, 1, 122, 124, 12, 113],⟨areaIndex (4,7,9),false,(117531/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[13, 1, 3, 123, 16, 120],⟨areaIndex (2,5,7),true,(144717/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(144717/1000000)⟩, ⟨areaIndex (4,7,9),false,(117531/250000)⟩, ⟨areaIndex (4,7,9),true,(48657/200000)⟩,
   ⟨areaIndex (3,4,7),true,(21861/125000)⟩, ⟨areaIndex (2,7,9),true,(48771/500000)⟩, ⟨areaIndex (1,5,7),false,(554293/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(12603/25000)⟩, ⟨areaIndex (2,8,9),false,(557863/1000000)⟩, ⟨areaIndex (5,7,9),false,(498223/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(404389/1000000)⟩, ⟨areaIndex (2,3,4),false,(669051/1000000)⟩, ⟨areaIndex (4,5,9),true,(26671/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[96, 15, 4, 0, 36, 117, 115],⟨areaIndex (3,4,7),true,(96049/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[8, 27, 5, 121, 63, 24, 41],⟨areaIndex (1,5,7),true,(4828/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[11, 110, 111, 112, 22, 7],⟨areaIndex (1,5,8),false,(425663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[12, 111, 112, 113, 22, 1],⟨areaIndex (1,7,8),true,(144947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[13, 112, 113, 114, 45, 44, 133],⟨areaIndex (1,8,9),true,(379099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[14, 113, 114, 115, 70, 6],⟨areaIndex (4,8,9),false,(162131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,7,9, false⟩,[15, 114, 115, 116, 8, 21],⟨areaIndex (7,8,9),true,(12699/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[15, 0, 113, 115, 7, 128],⟨areaIndex (2,5,8),true,(156557/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[117, 1],⟨areaIndex (1,4,9),true,(18171/25000)⟩⟩, .regular ⟨.polynomial 35,[5, 117],⟨areaIndex (1,5,9),true,(744797/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[142, 6, 119],⟨areaIndex (1,4,7),true,(330947/1000000)⟩⟩, .regular ⟨.polynomial 49,[111, 0, 140],⟨areaIndex (4,7,9),false,(468099/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(468099/1000000)⟩, ⟨areaIndex (1,4,7),true,(330947/1000000)⟩, ⟨areaIndex (1,5,9),true,(744797/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(18171/25000)⟩, ⟨areaIndex (2,5,8),true,(156557/1000000)⟩, ⟨areaIndex (7,8,9),true,(12699/100000)⟩,
   ⟨areaIndex (4,8,9),false,(162131/500000)⟩, ⟨areaIndex (1,8,9),true,(379099/1000000)⟩, ⟨areaIndex (1,7,8),true,(144947/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(425663/1000000)⟩, ⟨areaIndex (1,5,7),true,(4828/15625)⟩, ⟨areaIndex (3,4,7),true,(96049/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 39,[138, 136, 11],⟨areaIndex (2,3,4),true,(189049/500000)⟩⟩, .regular ⟨.polynomial 40,[136, 5, 123],⟨areaIndex (2,4,5),true,(342557/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[138, 18, 16],⟨areaIndex (2,4,9),true,(433827/1000000)⟩⟩, .regular ⟨.polynomial 50,[135, 19, 8],⟨areaIndex (2,8,9),true,(79383/250000)⟩⟩,
   .regular ⟨.polynomial 42,[124, 122, 9],⟨areaIndex (5,7,9),true,(31299/100000)⟩⟩, .regular ⟨.polynomial 5,[3, 21, 141, 138, 31],⟨areaIndex (2,5,7),true,(146409/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 124, 139, 126, 26],⟨areaIndex (2,5,8),true,(156873/1000000)⟩⟩, .regular ⟨.polynomial 51,[8, 127, 17, 128, 28],⟨areaIndex (1,7,8),true,(14717/100000)⟩⟩,
   .regular ⟨.polynomial 8,[152, 4, 15, 143, 14],⟨areaIndex (1,2,8),true,(199797/1000000)⟩⟩, .regular ⟨.polynomial 9,[157, 4, 150, 142, 120],⟨areaIndex (2,7,9),true,(4897/50000)⟩⟩,
   .regular ⟨.polynomial 44,[130, 7, 128, 146, 5, 145, 35],⟨areaIndex (7,8,9),true,(135639/1000000)⟩⟩, .regular ⟨.polynomial 14,[6, 155, 152, 133, 13, 132, 17],⟨areaIndex (1,5,7),true,(330051/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(330051/1000000)⟩, ⟨areaIndex (7,8,9),true,(135639/1000000)⟩, ⟨areaIndex (2,7,9),true,(4897/50000)⟩,
   ⟨areaIndex (1,2,8),true,(199797/1000000)⟩, ⟨areaIndex (1,7,8),true,(14717/100000)⟩, ⟨areaIndex (2,5,8),true,(156873/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(146409/1000000)⟩, ⟨areaIndex (5,7,9),true,(31299/100000)⟩, ⟨areaIndex (2,8,9),true,(79383/250000)⟩,
   ⟨areaIndex (2,4,9),true,(433827/1000000)⟩, ⟨areaIndex (2,4,5),true,(342557/1000000)⟩, ⟨areaIndex (2,3,4),true,(189049/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 14,[7, 156, 153, 134, 14, 133, 29],⟨areaIndex (4,8,9),true,(4827/25000)⟩⟩, .regular ⟨.polynomial 45,[14, 131, 154, 135, 16, 133, 22],⟨areaIndex (4,7,9),true,(251427/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 132, 155, 136, 17, 134, 14],⟨areaIndex (1,5,8),true,(228633/1000000)⟩⟩, .regular ⟨.polynomial 18,[6, 159, 150],⟨areaIndex (1,2,4),true,(385797/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 127, 93],⟨areaIndex (1,4,5),false,(535357/1000000)⟩⟩, .regular ⟨.polynomial 20,[161, 9, 138],⟨areaIndex (1,4,7),true,(33317/100000)⟩⟩,
   .regular ⟨.polynomial 21,[0, 130, 159],⟨areaIndex (4,7,9),false,(116469/250000)⟩⟩, .regular ⟨.polynomial 52,[163, 131, 6],⟨areaIndex (1,8,9),false,(302983/500000)⟩⟩,
   .regular ⟨.polynomial 23,[155, 13, 142],⟨areaIndex (2,4,5),true,(342873/1000000)⟩⟩, .regular ⟨.polynomial 24,[157, 11, 7],⟨areaIndex (2,4,9),true,(442367/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[142, 140, 11],⟨areaIndex (5,7,9),true,(321639/1000000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (2,4,9),false,(657127/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(657127/1000000)⟩, ⟨areaIndex (5,7,9),true,(321639/1000000)⟩, ⟨areaIndex (2,4,9),true,(442367/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(342873/1000000)⟩, ⟨areaIndex (1,8,9),false,(302983/500000)⟩, ⟨areaIndex (4,7,9),false,(116469/250000)⟩,
   ⟨areaIndex (1,4,7),true,(33317/100000)⟩, ⟨areaIndex (1,4,5),false,(535357/1000000)⟩, ⟨areaIndex (1,2,4),true,(385797/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(228633/1000000)⟩, ⟨areaIndex (4,7,9),true,(251427/1000000)⟩, ⟨areaIndex (4,8,9),true,(4827/25000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 28,[2],⟨areaIndex (2,4,5),false,(557633/1000000)⟩⟩, .support 30 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [148, 43] ⟨areaIndex (1,4,5),true,(17689/125000)⟩,
   .support 31 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [149, 46] ⟨areaIndex (4,5,9),true,(143121/1000000)⟩, .regular ⟨.polynomial 33,[6],⟨areaIndex (2,3,4),false,(657127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,7,9, true⟩,[46, 149, 20, 172, 169, 9],⟨areaIndex (7,8,9),false,(27683/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,4,5, true⟩,[141, 15, 170, 11, 12, 106],⟨areaIndex (4,5,7),false,(196941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,5,9, false⟩,[142, 16, 171, 12, 141, 3],⟨areaIndex (5,7,9),false,(242229/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,4, false⟩,[142, 8, 172, 19, 5, 143],⟨areaIndex (1,4,7),false,(245731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[143, 9, 173, 20, 143],⟨areaIndex (1,5,7),false,(270779/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[144, 10, 174, 21, 181, 166],⟨areaIndex (2,7,9),true,(98781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,9, true⟩,[145, 11, 175, 22, 37, 7],⟨areaIndex (4,7,9),true,(258409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[7, 46, 171, 173, 186, 19],⟨areaIndex (1,2,7),true,(18817/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(18817/200000)⟩, ⟨areaIndex (4,7,9),true,(258409/1000000)⟩, ⟨areaIndex (2,7,9),true,(98781/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(270779/500000)⟩, ⟨areaIndex (1,4,7),false,(245731/500000)⟩, ⟨areaIndex (5,7,9),false,(242229/500000)⟩,
   ⟨areaIndex (4,5,7),false,(196941/500000)⟩, ⟨areaIndex (7,8,9),false,(27683/100000)⟩, ⟨areaIndex (2,3,4),false,(657127/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(143121/1000000)⟩, ⟨areaIndex (1,4,5),true,(17689/125000)⟩, ⟨areaIndex (2,4,5),false,(557633/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[8, 47, 172, 174, 12, 163],⟨areaIndex (4,7,9),false,(228983/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[13, 2, 3, 173, 16, 170],⟨areaIndex (2,5,7),true,(149759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[146, 15, 4, 0, 37, 167, 165],⟨areaIndex (3,4,7),true,(25769/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[9, 159, 160, 161, 23, 113, 3],⟨areaIndex (1,2,8),true,(103311/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[10, 160, 161, 162, 23, 7],⟨areaIndex (1,5,8),false,(206113/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[11, 161, 162, 163, 23, 29],⟨areaIndex (1,7,8),true,(156593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[12, 162, 163, 164, 45, 44, 183],⟨areaIndex (1,8,9),true,(396553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[13, 163, 164, 165, 120, 6],⟨areaIndex (4,8,9),false,(62791/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,7,9, false⟩,[14, 164, 165, 166, 9, 21],⟨areaIndex (7,8,9),true,(27391/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[14, 0, 163, 165, 7, 178],⟨areaIndex (2,5,8),true,(161973/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[167, 1],⟨areaIndex (1,4,9),true,(147361/200000)⟩⟩, .regular ⟨.polynomial 35,[5, 167],⟨areaIndex (1,5,9),true,(756443/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(756443/1000000)⟩, ⟨areaIndex (1,4,9),true,(147361/200000)⟩, ⟨areaIndex (2,5,8),true,(161973/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(27391/200000)⟩, ⟨areaIndex (4,8,9),false,(62791/200000)⟩, ⟨areaIndex (1,8,9),true,(396553/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(156593/1000000)⟩, ⟨areaIndex (1,5,8),false,(206113/500000)⟩, ⟨areaIndex (1,2,8),true,(103311/500000)⟩,
   ⟨areaIndex (3,4,7),true,(25769/125000)⟩, ⟨areaIndex (2,5,7),true,(149759/1000000)⟩, ⟨areaIndex (4,7,9),false,(228983/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 53,[12, 194, 186],⟨areaIndex (1,2,3),true,(56017/200000)⟩⟩, .regular ⟨.polynomial 37,[9, 193, 184],⟨areaIndex (1,2,4),true,(196311/500000)⟩⟩,
   .regular ⟨.polynomial 38,[194, 8, 171],⟨areaIndex (1,4,7),true,(342593/1000000)⟩⟩, .regular ⟨.polynomial 38,[19, 195, 172],⟨areaIndex (1,7,8),false,(152731/500000)⟩⟩,
   .regular ⟨.polynomial 49,[164, 1, 193],⟨areaIndex (4,7,9),false,(456453/1000000)⟩⟩, .regular ⟨.polynomial 39,[191, 189, 14],⟨areaIndex (2,3,4),true,(49019/125000)⟩⟩,
   .regular ⟨.polynomial 40,[189, 8, 176],⟨areaIndex (2,4,5),true,(347973/1000000)⟩⟩, .regular ⟨.polynomial 41,[191, 21, 20],⟨areaIndex (2,4,9),true,(45019/100000)⟩⟩,
   .regular ⟨.polynomial 50,[188, 22, 11],⟨areaIndex (2,8,9),true,(10273/31250)⟩⟩, .regular ⟨.polynomial 42,[177, 175, 12],⟨areaIndex (5,7,9),true,(64591/200000)⟩⟩,
   .regular ⟨.polynomial 54,[9, 194, 8, 196, 30],⟨areaIndex (1,2,7),true,(23801/250000)⟩⟩, .regular ⟨.polynomial 5,[4, 25, 195, 192, 35],⟨areaIndex (2,5,7),true,(75263/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(75263/500000)⟩, ⟨areaIndex (1,2,7),true,(23801/250000)⟩, ⟨areaIndex (5,7,9),true,(64591/200000)⟩,
   ⟨areaIndex (2,8,9),true,(10273/31250)⟩, ⟨areaIndex (2,4,9),true,(45019/100000)⟩, ⟨areaIndex (2,4,5),true,(347973/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(49019/125000)⟩, ⟨areaIndex (4,7,9),false,(456453/1000000)⟩, ⟨areaIndex (1,7,8),false,(152731/500000)⟩,
   ⟨areaIndex (1,4,7),true,(342593/1000000)⟩, ⟨areaIndex (1,2,4),true,(196311/500000)⟩, ⟨areaIndex (1,2,3),true,(56017/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 7,[0, 178, 193, 180, 29],⟨areaIndex (2,5,8),true,(162121/1000000)⟩⟩, .regular ⟨.polynomial 51,[10, 181, 49, 182, 31],⟨areaIndex (1,7,8),true,(79409/500000)⟩⟩,
   .regular ⟨.polynomial 8,[206, 5, 19, 197, 18],⟨areaIndex (1,2,8),true,(42969/200000)⟩⟩, .regular ⟨.polynomial 55,[207, 183, 48, 184, 11],⟨areaIndex (4,5,8),true,(97923/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[212, 6, 205, 197, 175],⟨areaIndex (2,7,9),true,(98909/1000000)⟩⟩, .regular ⟨.polynomial 56,[185, 213, 197, 17, 4, 206, 45],⟨areaIndex (2,5,7),true,(9703/62500)⟩⟩,
   .regular ⟨.polynomial 43,[8, 16, 207, 11, 18, 202, 42],⟨areaIndex (1,5,7),true,(174631/500000)⟩⟩, .regular ⟨.polynomial 44,[187, 11, 185, 203, 9, 202, 42],⟨areaIndex (7,8,9),true,(36113/250000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 212, 209, 4, 20, 189, 35],⟨areaIndex (4,8,9),true,(202177/1000000)⟩⟩, .regular ⟨.polynomial 45,[18, 187, 210, 5, 22, 189, 28],⟨areaIndex (4,7,9),true,(33201/125000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 188, 211, 6, 23, 190, 17],⟨areaIndex (1,5,8),true,(239873/1000000)⟩⟩, .regular ⟨.polynomial 57,[23, 192, 24, 191, 148, 19, 42],⟨areaIndex (1,4,5),true,(82001/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(82001/500000)⟩, ⟨areaIndex (1,5,8),true,(239873/1000000)⟩, ⟨areaIndex (4,7,9),true,(33201/125000)⟩,
   ⟨areaIndex (4,8,9),true,(202177/1000000)⟩, ⟨areaIndex (7,8,9),true,(36113/250000)⟩, ⟨areaIndex (1,5,7),true,(174631/500000)⟩,
   ⟨areaIndex (2,5,7),true,(9703/62500)⟩, ⟨areaIndex (2,7,9),true,(98909/1000000)⟩, ⟨areaIndex (4,5,8),true,(97923/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(42969/200000)⟩, ⟨areaIndex (1,7,8),true,(79409/500000)⟩, ⟨areaIndex (2,5,8),true,(162121/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 58,[13, 218, 210],⟨areaIndex (1,2,3),true,(70301/250000)⟩⟩, .regular ⟨.polynomial 18,[10, 217, 208],⟨areaIndex (1,2,4),true,(80169/200000)⟩⟩,
   .regular ⟨.polynomial 46,[27, 185, 151],⟨areaIndex (1,4,5),false,(32837/62500)⟩⟩, .regular ⟨.polynomial 20,[219, 13, 196],⟨areaIndex (1,4,7),true,(172409/500000)⟩⟩,
   .regular ⟨.polynomial 21,[0, 188, 217],⟨areaIndex (4,7,9),false,(113557/250000)⟩⟩, .regular ⟨.polynomial 52,[221, 189, 8],⟨areaIndex (1,8,9),false,(596869/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 219, 20],⟨areaIndex (1,5,9),true,(765217/1000000)⟩⟩, .regular ⟨.polynomial 23,[214, 18, 15],⟨areaIndex (2,4,5),true,(88261/250000)⟩⟩,
   .regular ⟨.polynomial 24,[216, 15, 10],⟨areaIndex (2,4,9),true,(457517/1000000)⟩⟩, .regular ⟨.polynomial 60,[17, 202, 201],⟨areaIndex (4,5,7),true,(283923/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[202, 200, 14],⟨areaIndex (5,7,9),true,(82613/250000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (2,4,9),false,(161739/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(161739/250000)⟩, ⟨areaIndex (5,7,9),true,(82613/250000)⟩, ⟨areaIndex (4,5,7),true,(283923/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(457517/1000000)⟩, ⟨areaIndex (2,4,5),true,(88261/250000)⟩, ⟨areaIndex (1,5,9),true,(765217/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(596869/1000000)⟩, ⟨areaIndex (4,7,9),false,(113557/250000)⟩, ⟨areaIndex (1,4,7),true,(172409/500000)⟩,
   ⟨areaIndex (1,4,5),false,(32837/62500)⟩, ⟨areaIndex (1,2,4),true,(80169/200000)⟩, ⟨areaIndex (1,2,3),true,(70301/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 28,[3],⟨areaIndex (2,4,5),false,(542483/1000000)⟩⟩, .support 31 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [3, 54] ⟨areaIndex (4,5,9),true,(74733/500000)⟩,
   .regular ⟨.polynomial 32,[13],⟨areaIndex (1,2,5),true,(70301/250000)⟩⟩, .regular ⟨.polynomial 33,[7],⟨areaIndex (2,3,4),false,(161739/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,7,9, true⟩,[56, 209, 26, 232, 229, 11],⟨areaIndex (7,8,9),false,(132361/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,4,5, true⟩,[201, 19, 230, 13, 14, 166],⟨areaIndex (4,5,7),false,(385813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,5,9, false⟩,[202, 20, 231, 14, 201, 4],⟨areaIndex (5,7,9),false,(471311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,4, false⟩,[202, 8, 232, 24, 19, 203],⟨areaIndex (1,4,7),false,(481053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[203, 9, 233, 25, 203],⟨areaIndex (1,5,7),false,(106549/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[204, 10, 234, 26, 241, 226],⟨areaIndex (2,7,9),true,(49819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,9, true⟩,[205, 11, 235, 27, 47, 8],⟨areaIndex (4,7,9),true,(269169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[7, 56, 231, 233, 22, 21],⟨areaIndex (1,2,7),true,(24511/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(24511/250000)⟩, ⟨areaIndex (4,7,9),true,(269169/1000000)⟩, ⟨areaIndex (2,7,9),true,(49819/500000)⟩,
   ⟨areaIndex (1,5,7),false,(106549/200000)⟩, ⟨areaIndex (1,4,7),false,(481053/1000000)⟩, ⟨areaIndex (5,7,9),false,(471311/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(385813/1000000)⟩, ⟨areaIndex (7,8,9),false,(132361/500000)⟩, ⟨areaIndex (2,3,4),false,(161739/250000)⟩,
   ⟨areaIndex (1,2,5),true,(70301/250000)⟩, ⟨areaIndex (4,5,9),true,(74733/500000)⟩, ⟨areaIndex (2,4,5),false,(542483/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[8, 57, 232, 234, 12, 223],⟨areaIndex (4,7,9),false,(111897/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[205, 14, 3, 31, 43, 226, 224],⟨areaIndex (3,4,7),true,(214983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[8, 218, 219, 34, 24, 11, 2],⟨areaIndex (1,2,8),true,(13449/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[9, 219, 220, 35, 24, 6],⟨areaIndex (1,5,8),false,(80511/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[10, 220, 221, 36, 24, 33],⟨areaIndex (1,7,8),true,(167307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[11, 221, 222, 37, 54, 22, 242],⟨areaIndex (1,8,9),true,(205113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[12, 222, 223, 38, 12],⟨areaIndex (4,5,8),false,(199813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[13, 223, 224, 39, 180, 6],⟨areaIndex (4,8,9),false,(9549/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,7,9, false⟩,[14, 224, 225, 40, 9, 21],⟨areaIndex (7,8,9),true,(72269/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[14, 0, 223, 225, 39, 238],⟨areaIndex (2,5,8),true,(6703/40000)⟩⟩,
   .regular ⟨.polynomial 34,[227, 1],⟨areaIndex (1,4,9),true,(186097/250000)⟩⟩, .regular ⟨.polynomial 53,[11, 253, 245],⟨areaIndex (1,2,3),true,(71011/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(71011/250000)⟩, ⟨areaIndex (1,4,9),true,(186097/250000)⟩, ⟨areaIndex (2,5,8),true,(6703/40000)⟩,
   ⟨areaIndex (7,8,9),true,(72269/500000)⟩, ⟨areaIndex (4,8,9),false,(9549/31250)⟩, ⟨areaIndex (4,5,8),false,(199813/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(205113/500000)⟩, ⟨areaIndex (1,7,8),true,(167307/1000000)⟩, ⟨areaIndex (1,5,8),false,(80511/200000)⟩,
   ⟨areaIndex (1,2,8),true,(13449/62500)⟩, ⟨areaIndex (3,4,7),true,(214983/1000000)⟩, ⟨areaIndex (4,7,9),false,(111897/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 37,[9, 252, 243],⟨areaIndex (1,2,4),true,(12537/31250)⟩⟩, .regular ⟨.polynomial 38,[253, 8, 230],⟨areaIndex (1,4,7),true,(353307/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[18, 254, 231],⟨areaIndex (1,7,8),false,(295053/1000000)⟩⟩, .regular ⟨.polynomial 49,[223, 1, 252],⟨areaIndex (4,7,9),false,(445739/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[45, 253, 29],⟨areaIndex (1,5,9),true,(386357/500000)⟩⟩, .regular ⟨.polynomial 39,[251, 249, 15],⟨areaIndex (2,3,4),true,(400983/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[250, 20, 19],⟨areaIndex (2,4,9),true,(461807/1000000)⟩⟩, .regular ⟨.polynomial 50,[247, 21, 10],⟨areaIndex (2,8,9),true,(42147/125000)⟩⟩,
   .regular ⟨.polynomial 42,[236, 234, 11],⟨areaIndex (5,7,9),true,(165269/500000)⟩⟩, .regular ⟨.polynomial 54,[9, 253, 8, 255, 29],⟨areaIndex (1,2,7),true,(98501/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[262, 2, 16, 253, 14],⟨areaIndex (1,2,8),true,(14217/62500)⟩⟩, .regular ⟨.polynomial 55,[263, 239, 48, 240, 8],⟨areaIndex (4,5,8),true,(2623/25000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(2623/25000)⟩, ⟨areaIndex (1,2,8),true,(14217/62500)⟩, ⟨areaIndex (1,2,7),true,(98501/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(165269/500000)⟩, ⟨areaIndex (2,8,9),true,(42147/125000)⟩, ⟨areaIndex (2,4,9),true,(461807/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(400983/1000000)⟩, ⟨areaIndex (1,5,9),true,(386357/500000)⟩, ⟨areaIndex (4,7,9),false,(445739/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(295053/1000000)⟩, ⟨areaIndex (1,4,7),true,(353307/1000000)⟩, ⟨areaIndex (1,2,4),true,(12537/31250)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 9,[268, 3, 261, 253, 231],⟨areaIndex (2,7,9),true,(49823/500000)⟩⟩, .regular ⟨.polynomial 56,[241, 269, 253, 8, 15, 262, 43],⟨areaIndex (2,5,7),true,(160999/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[55, 257, 242, 13, 51, 258, 37],⟨areaIndex (1,7,8),true,(84887/500000)⟩⟩, .regular ⟨.polynomial 44,[243, 8, 241, 259, 6, 258, 38],⟨areaIndex (7,8,9),true,(75889/500000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 268, 265, 4, 11, 245, 20],⟨areaIndex (1,5,7),true,(91927/250000)⟩⟩, .regular ⟨.polynomial 14,[8, 269, 266, 5, 12, 246, 32],⟨areaIndex (4,8,9),true,(210907/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 244, 267, 6, 19, 246, 26],⟨areaIndex (4,7,9),true,(277833/1000000)⟩⟩, .regular ⟨.polynomial 45,[17, 245, 268, 7, 20, 247, 15],⟨areaIndex (1,5,8),true,(62729/250000)⟩⟩,
   .regular ⟨.polynomial 57,[15, 249, 21, 248, 205, 17, 39],⟨areaIndex (1,4,5),true,(38383/200000)⟩⟩, .regular ⟨.polynomial 58,[11, 275, 267],⟨areaIndex (1,2,3),true,(284501/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 274, 265],⟨areaIndex (1,2,4),true,(12921/31250)⟩⟩, .regular ⟨.polynomial 62,[275, 31, 28],⟨areaIndex (1,4,5),false,(63671/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(63671/125000)⟩, ⟨areaIndex (1,2,4),true,(12921/31250)⟩, ⟨areaIndex (1,2,3),true,(284501/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(38383/200000)⟩, ⟨areaIndex (1,5,8),true,(62729/250000)⟩, ⟨areaIndex (4,7,9),true,(277833/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(210907/1000000)⟩, ⟨areaIndex (1,5,7),true,(91927/250000)⟩, ⟨areaIndex (7,8,9),true,(75889/500000)⟩,
   ⟨areaIndex (1,7,8),true,(84887/500000)⟩, ⟨areaIndex (2,5,7),true,(160999/1000000)⟩, ⟨areaIndex (2,7,9),true,(49823/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 20,[276, 9, 253],⟨areaIndex (1,4,7),true,(177887/500000)⟩⟩, .regular ⟨.polynomial 21,[0, 245, 274],⟨areaIndex (4,7,9),false,(55409/125000)⟩⟩,
   .regular ⟨.polynomial 52,[278, 246, 8],⟨areaIndex (1,8,9),false,(588139/1000000)⟩⟩, .regular ⟨.polynomial 59,[10, 276, 18],⟨areaIndex (1,5,9),true,(395623/500000)⟩⟩,
   .regular ⟨.polynomial 23,[271, 30, 16],⟨areaIndex (2,4,5),true,(73099/200000)⟩⟩, .regular ⟨.polynomial 24,[273, 16, 10],⟨areaIndex (2,4,9),true,(470479/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[18, 259, 258],⟨areaIndex (4,5,7),true,(7273/25000)⟩⟩, .regular ⟨.polynomial 48,[259, 257, 15],⟨areaIndex (5,7,9),true,(168889/500000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (2,4,9),false,(126901/200000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (2,4,5),false,(529521/1000000)⟩⟩,
   .support 31 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [3, 51] ⟨areaIndex (4,5,9),true,(19611/125000)⟩, .regular ⟨.polynomial 33,[6],⟨areaIndex (2,3,4),false,(126901/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(126901/200000)⟩, ⟨areaIndex (4,5,9),true,(19611/125000)⟩, ⟨areaIndex (2,4,5),false,(529521/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(126901/200000)⟩, ⟨areaIndex (5,7,9),true,(168889/500000)⟩, ⟨areaIndex (4,5,7),true,(7273/25000)⟩,
   ⟨areaIndex (2,4,9),true,(470479/1000000)⟩, ⟨areaIndex (2,4,5),true,(73099/200000)⟩, ⟨areaIndex (1,5,9),true,(395623/500000)⟩,
   ⟨areaIndex (1,8,9),false,(588139/1000000)⟩, ⟨areaIndex (4,7,9),false,(55409/125000)⟩, ⟨areaIndex (1,4,7),true,(177887/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,7,9, true⟩,[52, 265, 21, 288, 285, 10],⟨areaIndex (7,8,9),false,(253901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,4,5, true⟩,[257, 18, 286, 12, 13, 222],⟨areaIndex (4,5,7),false,(75031/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,5,9, false⟩,[258, 19, 287, 13, 257, 3],⟨areaIndex (5,7,9),false,(458793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,4, false⟩,[258, 7, 288, 22, 18, 259],⟨areaIndex (1,4,7),false,(471503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[259, 8, 289, 23, 259],⟨areaIndex (1,5,7),false,(525419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[260, 9, 290, 24, 297, 282],⟨areaIndex (2,7,9),true,(100351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,9, true⟩,[261, 10, 291, 25, 43, 7],⟨areaIndex (4,7,9),true,(55643/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[7, 53, 287, 289, 21, 20],⟨areaIndex (1,2,7),true,(51151/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[8, 54, 288, 290, 11, 279],⟨areaIndex (4,7,9),false,(217437/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[261, 13, 3, 31, 39, 282, 280],⟨areaIndex (3,4,7),true,(27671/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[8, 274, 275, 34, 22, 5],⟨areaIndex (1,5,8),false,(39119/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[9, 275, 276, 35, 22, 30],⟨areaIndex (1,7,8),true,(179349/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(179349/1000000)⟩, ⟨areaIndex (1,5,8),false,(39119/100000)⟩, ⟨areaIndex (3,4,7),true,(27671/125000)⟩,
   ⟨areaIndex (4,7,9),false,(217437/500000)⟩, ⟨areaIndex (1,2,7),true,(51151/500000)⟩, ⟨areaIndex (4,7,9),true,(55643/200000)⟩,
   ⟨areaIndex (2,7,9),true,(100351/1000000)⟩, ⟨areaIndex (1,5,7),false,(525419/1000000)⟩, ⟨areaIndex (1,4,7),false,(471503/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(458793/1000000)⟩, ⟨areaIndex (4,5,7),false,(75031/200000)⟩, ⟨areaIndex (7,8,9),false,(253901/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[10, 276, 277, 36, 49, 20, 297],⟨areaIndex (1,8,9),true,(42757/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[11, 277, 278, 37, 11],⟨areaIndex (4,5,8),false,(37831/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[12, 278, 279, 38, 235, 5],⟨areaIndex (4,8,9),false,(295123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,7,9, false⟩,[13, 279, 280, 39, 8, 19],⟨areaIndex (7,8,9),true,(152703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[13, 0, 278, 280, 38, 293],⟨areaIndex (2,5,8),true,(173313/1000000)⟩⟩, .regular ⟨.polynomial 34,[282, 1],⟨areaIndex (1,4,9),true,(752553/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 308, 300],⟨areaIndex (1,2,3),true,(144151/500000)⟩⟩, .regular ⟨.polynomial 38,[307, 7, 284],⟨areaIndex (1,4,7),true,(365349/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 308, 285],⟨areaIndex (1,7,8),false,(285503/1000000)⟩⟩, .regular ⟨.polynomial 1,[40, 306, 25],⟨areaIndex (1,5,9),true,(399243/500000)⟩⟩,
   .regular ⟨.polynomial 39,[304, 302, 12],⟨areaIndex (2,3,4),true,(50921/125000)⟩⟩, .regular ⟨.polynomial 40,[302, 6, 47],⟨areaIndex (2,4,5),true,(371233/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(371233/1000000)⟩, ⟨areaIndex (2,3,4),true,(50921/125000)⟩, ⟨areaIndex (1,5,9),true,(399243/500000)⟩,
   ⟨areaIndex (1,7,8),false,(285503/1000000)⟩, ⟨areaIndex (1,4,7),true,(365349/1000000)⟩, ⟨areaIndex (1,2,3),true,(144151/500000)⟩,
   ⟨areaIndex (1,4,9),true,(752553/1000000)⟩, ⟨areaIndex (2,5,8),true,(173313/1000000)⟩, ⟨areaIndex (7,8,9),true,(152703/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(295123/1000000)⟩, ⟨areaIndex (4,5,8),false,(37831/200000)⟩, ⟨areaIndex (1,8,9),true,(42757/100000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 50,[300, 18, 8],⟨areaIndex (2,8,9),true,(173027/500000)⟩⟩, .regular ⟨.polynomial 42,[289, 287, 9],⟨areaIndex (5,7,9),true,(338703/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 306, 39, 308, 26],⟨areaIndex (1,2,7),true,(102859/1000000)⟩⟩, .regular ⟨.polynomial 63,[7, 1, 312, 32, 22],⟨areaIndex (4,7,9),true,(287009/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[293, 2, 0, 292, 26],⟨areaIndex (7,8,9),true,(19389/125000)⟩⟩, .regular ⟨.polynomial 8,[317, 4, 16, 308, 14],⟨areaIndex (1,2,8),true,(121893/500000)⟩⟩,
   .regular ⟨.polynomial 55,[318, 294, 46, 295, 9],⟨areaIndex (4,5,8),true,(112027/1000000)⟩⟩, .regular ⟨.polynomial 65,[319, 2, 18, 296, 16],⟨areaIndex (1,7,8),true,(2869/15625)⟩⟩,
   .regular ⟨.polynomial 9,[324, 6, 317, 309, 287],⟨areaIndex (2,7,9),true,(100441/1000000)⟩⟩, .regular ⟨.polynomial 56,[297, 325, 309, 11, 16, 318, 42],⟨areaIndex (2,5,7),true,(42093/250000)⟩⟩,
   .regular ⟨.polynomial 43,[8, 47, 319, 10, 12, 314, 29],⟨areaIndex (2,4,9),true,(23679/50000)⟩⟩, .regular ⟨.polynomial 44,[299, 0, 297, 315, 9, 314, 37],⟨areaIndex (7,8,9),true,(31799/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(31799/200000)⟩, ⟨areaIndex (2,4,9),true,(23679/50000)⟩, ⟨areaIndex (2,5,7),true,(42093/250000)⟩,
   ⟨areaIndex (2,7,9),true,(100441/1000000)⟩, ⟨areaIndex (1,7,8),true,(2869/15625)⟩, ⟨areaIndex (4,5,8),true,(112027/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(121893/500000)⟩, ⟨areaIndex (7,8,9),true,(19389/125000)⟩, ⟨areaIndex (4,7,9),true,(287009/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(102859/1000000)⟩, ⟨areaIndex (5,7,9),true,(338703/1000000)⟩, ⟨areaIndex (2,8,9),true,(173027/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 14,[10, 324, 321, 5, 14, 301, 21],⟨areaIndex (1,5,7),true,(49207/125000)⟩⟩, .regular ⟨.polynomial 14,[11, 325, 322, 6, 15, 302, 32],⟨areaIndex (4,8,9),true,(221113/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[18, 300, 323, 7, 20, 302, 27],⟨areaIndex (4,7,9),true,(146199/500000)⟩⟩, .regular ⟨.polynomial 57,[17, 304, 21, 303, 260, 18, 38],⟨areaIndex (1,4,5),true,(112017/500000)⟩⟩,
   .regular ⟨.polynomial 58,[13, 330, 322],⟨areaIndex (1,2,3),true,(288859/1000000)⟩⟩, .regular ⟨.polynomial 18,[11, 329, 320],⟨areaIndex (1,2,4),true,(214893/500000)⟩⟩,
   .regular ⟨.polynomial 62,[330, 31, 28],⟨areaIndex (1,4,5),false,(97469/200000)⟩⟩, .regular ⟨.polynomial 20,[331, 11, 308],⟨areaIndex (1,4,7),true,(23101/62500)⟩⟩,
   .regular ⟨.polynomial 21,[0, 300, 329],⟨areaIndex (4,7,9),false,(42943/100000)⟩⟩, .regular ⟨.polynomial 52,[333, 301, 7],⟨areaIndex (1,8,9),false,(577933/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[325, 29, 15],⟨areaIndex (2,4,5),true,(18917/50000)⟩⟩, .regular ⟨.polynomial 24,[327, 14, 8],⟨areaIndex (2,4,9),true,(485839/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(485839/1000000)⟩, ⟨areaIndex (2,4,5),true,(18917/50000)⟩, ⟨areaIndex (1,8,9),false,(577933/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(42943/100000)⟩, ⟨areaIndex (1,4,7),true,(23101/62500)⟩, ⟨areaIndex (1,4,5),false,(97469/200000)⟩,
   ⟨areaIndex (1,2,4),true,(214893/500000)⟩, ⟨areaIndex (1,2,3),true,(288859/1000000)⟩, ⟨areaIndex (1,4,5),true,(112017/500000)⟩,
   ⟨areaIndex (4,7,9),true,(146199/500000)⟩, ⟨areaIndex (4,8,9),true,(221113/1000000)⟩, ⟨areaIndex (1,5,7),true,(49207/125000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 60,[17, 313, 312],⟨areaIndex (4,5,7),true,(298027/1000000)⟩⟩, .regular ⟨.polynomial 48,[313, 311, 13],⟨areaIndex (5,7,9),true,(68999/200000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (2,4,9),false,(31083/50000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (2,4,5),false,(514161/1000000)⟩⟩,
   .support 31 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [3, 49] ⟨areaIndex (4,5,9),true,(10273/62500)⟩, .regular ⟨.polynomial 33,[6],⟨areaIndex (2,3,4),false,(31083/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,7,9, true⟩,[50, 319, 22, 342, 339, 9],⟨areaIndex (7,8,9),false,(60421/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,4,5, true⟩,[311, 16, 340, 11, 12, 276],⟨areaIndex (4,5,7),false,(180699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,5,9, false⟩,[312, 17, 341, 12, 311, 3],⟨areaIndex (5,7,9),false,(55397/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,4, false⟩,[312, 7, 342, 20, 17, 313],⟨areaIndex (1,4,7),false,(230823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[313, 8, 343, 21, 313],⟨areaIndex (1,5,7),false,(259101/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[314, 9, 344, 22, 351, 336],⟨areaIndex (2,7,9),true,(101053/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(101053/1000000)⟩, ⟨areaIndex (1,5,7),false,(259101/500000)⟩, ⟨areaIndex (1,4,7),false,(230823/500000)⟩,
   ⟨areaIndex (5,7,9),false,(55397/125000)⟩, ⟨areaIndex (4,5,7),false,(180699/500000)⟩, ⟨areaIndex (7,8,9),false,(60421/250000)⟩,
   ⟨areaIndex (2,3,4),false,(31083/50000)⟩, ⟨areaIndex (4,5,9),true,(10273/62500)⟩, ⟨areaIndex (2,4,5),false,(514161/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(31083/50000)⟩, ⟨areaIndex (5,7,9),true,(68999/200000)⟩, ⟨areaIndex (4,5,7),true,(298027/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[6, 50, 340, 342, 19, 18],⟨areaIndex (1,2,7),true,(26877/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[7, 51, 341, 343, 10, 332],⟨areaIndex (4,7,9),false,(105437/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[314, 12, 2, 28, 39, 335, 333],⟨areaIndex (3,4,7),true,(226829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[7, 327, 328, 32, 20, 4],⟨areaIndex (1,5,8),false,(376911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[8, 328, 329, 33, 20, 27],⟨areaIndex (1,7,8),true,(39283/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[9, 329, 330, 34, 9],⟨areaIndex (4,5,8),false,(87699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[10, 330, 331, 35, 287, 4],⟨areaIndex (4,8,9),false,(35429/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,7,9, false⟩,[11, 331, 332, 36, 28, 17],⟨areaIndex (7,8,9),true,(82011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[11, 0, 330, 332, 34, 345],⟨areaIndex (2,5,8),true,(180967/1000000)⟩⟩, .regular ⟨.polynomial 53,[8, 359, 351],⟨areaIndex (1,2,3),true,(73377/250000)⟩⟩,
   .regular ⟨.polynomial 38,[358, 5, 335],⟨areaIndex (1,4,7),true,(76483/200000)⟩⟩, .regular ⟨.polynomial 38,[13, 359, 336],⟨areaIndex (1,7,8),false,(137823/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(137823/500000)⟩, ⟨areaIndex (1,4,7),true,(76483/200000)⟩, ⟨areaIndex (1,2,3),true,(73377/250000)⟩,
   ⟨areaIndex (2,5,8),true,(180967/1000000)⟩, ⟨areaIndex (7,8,9),true,(82011/500000)⟩, ⟨areaIndex (4,8,9),false,(35429/125000)⟩,
   ⟨areaIndex (4,5,8),false,(87699/500000)⟩, ⟨areaIndex (1,7,8),true,(39283/200000)⟩, ⟨areaIndex (1,5,8),false,(376911/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(226829/1000000)⟩, ⟨areaIndex (4,7,9),false,(105437/250000)⟩, ⟨areaIndex (1,2,7),true,(26877/250000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 49,[1, 357, 33],⟨areaIndex (1,4,9),true,(767813/1000000)⟩⟩, .regular ⟨.polynomial 1,[36, 358, 23],⟨areaIndex (1,5,9),true,(831651/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[9, 359, 6],⟨areaIndex (1,8,9),true,(453437/1000000)⟩⟩, .regular ⟨.polynomial 40,[354, 6, 44],⟨areaIndex (2,4,5),true,(192997/500000)⟩⟩,
   .regular ⟨.polynomial 42,[340, 338, 8],⟨areaIndex (5,7,9),true,(175011/500000)⟩⟩, .regular ⟨.polynomial 54,[7, 357, 35, 359, 23],⟨areaIndex (1,2,7),true,(27051/250000)⟩⟩,
   .regular ⟨.polynomial 67,[0, 342, 41, 354, 6],⟨areaIndex (2,5,7),true,(84661/500000)⟩⟩, .regular ⟨.polynomial 68,[1, 2, 364, 0, 20],⟨areaIndex (2,7,9),true,(51737/500000)⟩⟩,
   .regular ⟨.polynomial 63,[9, 3, 365, 31, 21],⟨areaIndex (4,7,9),true,(311789/1000000)⟩⟩, .regular ⟨.polynomial 64,[346, 4, 0, 345, 25],⟨areaIndex (7,8,9),true,(85153/500000)⟩⟩,
   .regular ⟨.polynomial 65,[370, 0, 7, 347, 15],⟨areaIndex (1,7,8),true,(204663/1000000)⟩⟩, .regular ⟨.polynomial 69,[348, 345, 45, 347, 28],⟨areaIndex (4,5,8),true,(12087/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(12087/100000)⟩, ⟨areaIndex (1,7,8),true,(204663/1000000)⟩, ⟨areaIndex (7,8,9),true,(85153/500000)⟩,
   ⟨areaIndex (4,7,9),true,(311789/1000000)⟩, ⟨areaIndex (2,7,9),true,(51737/500000)⟩, ⟨areaIndex (2,5,7),true,(84661/500000)⟩,
   ⟨areaIndex (1,2,7),true,(27051/250000)⟩, ⟨areaIndex (5,7,9),true,(175011/500000)⟩, ⟨areaIndex (2,4,5),true,(192997/500000)⟩,
   ⟨areaIndex (1,8,9),true,(453437/1000000)⟩, ⟨areaIndex (1,5,9),true,(831651/1000000)⟩, ⟨areaIndex (1,4,9),true,(767813/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 56,[348, 376, 360, 10, 15, 369, 38],⟨areaIndex (2,5,7),true,(88957/500000)⟩⟩, .regular ⟨.polynomial 43,[8, 43, 370, 9, 11, 365, 26],⟨areaIndex (2,4,9),true,(508827/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[350, 0, 348, 366, 9, 365, 34],⟨areaIndex (7,8,9),true,(172167/1000000)⟩⟩, .regular ⟨.polynomial 14,[10, 375, 372, 3, 13, 352, 20],⟨areaIndex (1,5,7),true,(427391/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 376, 373, 4, 14, 353, 29],⟨areaIndex (4,8,9),true,(233763/1000000)⟩⟩, .regular ⟨.polynomial 70,[47, 353, 368, 1, 377, 4, 33],⟨areaIndex (1,2,8),true,(66591/250000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 352, 375, 6, 17, 354, 26],⟨areaIndex (4,7,9),true,(156817/500000)⟩⟩, .regular ⟨.polynomial 57,[17, 356, 18, 355, 312, 19, 36],⟨areaIndex (1,4,5),true,(266473/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[14, 382, 374],⟨areaIndex (1,2,3),true,(73551/250000)⟩⟩, .regular ⟨.polynomial 18,[3, 381, 372],⟨areaIndex (1,2,4),true,(113091/250000)⟩⟩,
   .regular ⟨.polynomial 62,[382, 30, 28],⟨areaIndex (1,4,5),false,(459309/1000000)⟩⟩, .regular ⟨.polynomial 20,[383, 12, 360],⟨areaIndex (1,4,7),true,(390663/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(390663/1000000)⟩, ⟨areaIndex (1,4,5),false,(459309/1000000)⟩, ⟨areaIndex (1,2,4),true,(113091/250000)⟩,
   ⟨areaIndex (1,2,3),true,(73551/250000)⟩, ⟨areaIndex (1,4,5),true,(266473/1000000)⟩, ⟨areaIndex (4,7,9),true,(156817/500000)⟩,
   ⟨areaIndex (1,2,8),true,(66591/250000)⟩, ⟨areaIndex (4,8,9),true,(233763/1000000)⟩, ⟨areaIndex (1,5,7),true,(427391/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(172167/1000000)⟩, ⟨areaIndex (2,4,9),true,(508827/1000000)⟩, ⟨areaIndex (2,5,7),true,(88957/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 21,[0, 381, 5],⟨areaIndex (1,4,9),true,(797297/1000000)⟩⟩, .regular ⟨.polynomial 21,[1, 353, 382],⟨areaIndex (4,7,9),false,(408383/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[10, 383, 21],⟨areaIndex (1,5,9),true,(870413/1000000)⟩⟩, .regular ⟨.polynomial 59,[11, 354, 384],⟨areaIndex (5,7,9),false,(217903/500000)⟩⟩,
   .regular ⟨.polynomial 23,[379, 31, 16],⟨areaIndex (2,4,5),true,(394837/1000000)⟩⟩, .regular ⟨.polynomial 60,[17, 366, 365],⟨areaIndex (4,5,7),true,(30687/100000)⟩⟩,
   .regular ⟨.polynomial 71,[0, 11, 2],⟨areaIndex (4,5,9),true,(92349/500000)⟩⟩, .regular ⟨.polynomial 48,[367, 365, 16],⟨areaIndex (5,7,9),true,(358167/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (2,4,9),false,(605163/1000000)⟩⟩, .regular ⟨.polynomial 33,[4],⟨areaIndex (2,3,4),false,(605163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,7,9, true⟩,[48, 371, 23, 394, 391, 8],⟨areaIndex (7,8,9),false,(56277/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,4,5, true⟩,[363, 16, 392, 11, 12, 328],⟨areaIndex (4,5,7),false,(86071/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(86071/250000)⟩, ⟨areaIndex (7,8,9),false,(56277/250000)⟩, ⟨areaIndex (2,3,4),false,(605163/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(605163/1000000)⟩, ⟨areaIndex (5,7,9),true,(358167/1000000)⟩, ⟨areaIndex (4,5,9),true,(92349/500000)⟩,
   ⟨areaIndex (4,5,7),true,(30687/100000)⟩, ⟨areaIndex (2,4,5),true,(394837/1000000)⟩, ⟨areaIndex (5,7,9),false,(217903/500000)⟩,
   ⟨areaIndex (1,5,9),true,(870413/1000000)⟩, ⟨areaIndex (4,7,9),false,(408383/1000000)⟩, ⟨areaIndex (1,4,9),true,(797297/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,1,4, false⟩,[363, 4, 393, 20, 16, 364],⟨areaIndex (1,4,7),false,(445231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[364, 5, 394, 21, 364],⟨areaIndex (1,5,7),false,(50503/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,9, true⟩,[365, 6, 395, 22, 13, 7],⟨areaIndex (4,7,9),true,(316611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[5, 48, 391, 393, 18, 17],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[6, 49, 392, 394, 7, 383],⟨areaIndex (4,7,9),false,(404871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[5, 377, 378, 29, 17, 25],⟨areaIndex (1,7,8),true,(220977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[6, 378, 379, 30, 17, 15, 399],⟨areaIndex (1,8,9),true,(7707/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[7, 379, 380, 31, 7],⟨areaIndex (4,5,8),false,(39571/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[8, 380, 381, 32, 337, 3],⟨areaIndex (4,8,9),false,(134399/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,7,9, false⟩,[9, 381, 382, 33, 6, 13],⟨areaIndex (7,8,9),true,(91137/500000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 408, 400],⟨areaIndex (1,2,3),true,(30073/100000)⟩⟩, .regular ⟨.polynomial 38,[407, 5, 384],⟨areaIndex (1,4,7),true,(406977/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(406977/1000000)⟩, ⟨areaIndex (1,2,3),true,(30073/100000)⟩, ⟨areaIndex (7,8,9),true,(91137/500000)⟩,
   ⟨areaIndex (4,8,9),false,(134399/500000)⟩, ⟨areaIndex (4,5,8),false,(39571/250000)⟩, ⟨areaIndex (1,8,9),true,(7707/15625)⟩,
   ⟨areaIndex (1,7,8),true,(220977/1000000)⟩, ⟨areaIndex (4,7,9),false,(404871/1000000)⟩, ⟨areaIndex (1,2,7),true,(11473/100000)⟩,
   ⟨areaIndex (4,7,9),true,(316611/1000000)⟩, ⟨areaIndex (1,5,7),false,(50503/100000)⟩, ⟨areaIndex (1,4,7),false,(445231/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 38,[11, 408, 385],⟨areaIndex (1,7,8),false,(259231/1000000)⟩⟩, .regular ⟨.polynomial 49,[377, 1, 406],⟨areaIndex (4,7,9),false,(392069/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[410, 7, 33],⟨areaIndex (1,4,9),true,(820011/1000000)⟩⟩, .regular ⟨.polynomial 1,[35, 408, 19],⟨areaIndex (1,5,9),true,(439279/500000)⟩⟩,
   .regular ⟨.polynomial 66,[10, 409, 6],⟨areaIndex (1,8,9),true,(496251/1000000)⟩⟩, .regular ⟨.polynomial 41,[405, 45, 14],⟨areaIndex (2,4,9),true,(102617/200000)⟩⟩,
   .regular ⟨.polynomial 42,[390, 388, 8],⟨areaIndex (5,7,9),true,(184137/500000)⟩⟩, .regular ⟨.polynomial 72,[35, 412, 7, 3, 383],⟨areaIndex (1,5,7),true,(107151/250000)⟩⟩,
   .regular ⟨.polynomial 54,[9, 408, 34, 410, 22],⟨areaIndex (1,2,7),true,(115733/1000000)⟩⟩, .regular ⟨.polynomial 73,[417, 3, 6, 408, 12],⟨areaIndex (1,2,4),true,(46123/100000)⟩⟩,
   .regular ⟨.polynomial 67,[1, 394, 2, 406, 9],⟨areaIndex (2,5,7),true,(97641/500000)⟩⟩, .regular ⟨.polynomial 68,[2, 4, 416, 0, 21],⟨areaIndex (2,7,9),true,(60177/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(60177/500000)⟩, ⟨areaIndex (2,5,7),true,(97641/500000)⟩, ⟨areaIndex (1,2,4),true,(46123/100000)⟩,
   ⟨areaIndex (1,2,7),true,(115733/1000000)⟩, ⟨areaIndex (1,5,7),true,(107151/250000)⟩, ⟨areaIndex (5,7,9),true,(184137/500000)⟩,
   ⟨areaIndex (2,4,9),true,(102617/200000)⟩, ⟨areaIndex (1,8,9),true,(496251/1000000)⟩, ⟨areaIndex (1,5,9),true,(439279/500000)⟩,
   ⟨areaIndex (1,4,9),true,(820011/1000000)⟩, ⟨areaIndex (4,7,9),false,(392069/1000000)⟩, ⟨areaIndex (1,7,8),false,(259231/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 63,[12, 5, 417, 30, 10],⟨areaIndex (1,5,7),true,(455067/1000000)⟩⟩, .regular ⟨.polynomial 63,[13, 6, 418, 31, 23],⟨areaIndex (4,7,9),true,(353281/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[410, 7, 2, 398, 27],⟨areaIndex (2,5,7),true,(201869/1000000)⟩⟩, .regular ⟨.polynomial 64,[400, 8, 1, 399, 27],⟨areaIndex (7,8,9),true,(19491/100000)⟩⟩,
   .regular ⟨.polynomial 55,[15, 20, 424, 400, 401],⟨areaIndex (1,5,8),false,(174103/500000)⟩⟩, .regular ⟨.polynomial 65,[425, 1, 12, 402, 20],⟨areaIndex (1,7,8),true,(239131/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[426, 2, 13, 403, 17],⟨areaIndex (4,8,9),true,(61989/250000)⟩⟩, .regular ⟨.polynomial 75,[1, 401, 14, 403, 32],⟨areaIndex (1,5,8),true,(75953/250000)⟩⟩,
   .regular ⟨.polynomial 69,[405, 402, 1, 404, 33],⟨areaIndex (4,5,8),true,(7043/50000)⟩⟩, .regular ⟨.polynomial 69,[406, 403, 2, 405, 25],⟨areaIndex (7,8,9),true,(200329/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[406, 19, 407, 18, 1, 427, 34],⟨areaIndex (1,8,9),true,(496877/1000000)⟩⟩, .regular ⟨.polynomial 61,[10, 422, 407, 13, 3, 423, 22],⟨areaIndex (2,4,5),true,(218859/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(218859/500000)⟩, ⟨areaIndex (1,8,9),true,(496877/1000000)⟩, ⟨areaIndex (7,8,9),true,(200329/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(7043/50000)⟩, ⟨areaIndex (1,5,8),true,(75953/250000)⟩, ⟨areaIndex (4,8,9),true,(61989/250000)⟩,
   ⟨areaIndex (1,7,8),true,(239131/1000000)⟩, ⟨areaIndex (1,5,8),false,(174103/500000)⟩, ⟨areaIndex (7,8,9),true,(19491/100000)⟩,
   ⟨areaIndex (2,5,7),true,(201869/1000000)⟩, ⟨areaIndex (4,7,9),true,(353281/1000000)⟩, ⟨areaIndex (1,5,7),true,(455067/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 43,[17, 14, 429, 0, 20, 424, 39],⟨areaIndex (1,5,7),true,(96593/200000)⟩⟩, .regular ⟨.polynomial 43,[35, 40, 430, 1, 21, 425, 18],⟨areaIndex (1,2,4),false,(31093/62500)⟩⟩,
   .regular ⟨.polynomial 77,[4, 16, 3, 426, 431, 425, 41],⟨areaIndex (1,7,8),true,(243333/1000000)⟩⟩, .regular ⟨.polynomial 14,[37, 30, 20, 435, 432, 6, 412],⟨areaIndex (1,5,9),false,(190111/200000)⟩⟩,
   .regular ⟨.polynomial 70,[18, 412, 427, 3, 436, 13, 40],⟨areaIndex (1,2,8),true,(309581/1000000)⟩⟩, .regular ⟨.polynomial 45,[29, 411, 434, 8, 26, 413, 12],⟨areaIndex (4,7,9),true,(365329/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[30, 412, 435, 9, 27, 414, 28],⟨areaIndex (1,5,8),true,(324457/1000000)⟩⟩, .regular ⟨.polynomial 18,[5, 2, 430],⟨areaIndex (1,4,8),false,(94907/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[0, 1, 11],⟨areaIndex (1,4,5),true,(37041/100000)⟩⟩, .regular ⟨.polynomial 46,[0, 5, 374],⟨areaIndex (1,4,9),false,(177229/200000)⟩⟩,
   .regular ⟨.polynomial 20,[442, 7, 419],⟨areaIndex (1,4,7),true,(429333/1000000)⟩⟩, .regular ⟨.polynomial 21,[1, 440, 5],⟨areaIndex (1,4,7),false,(53477/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(53477/125000)⟩, ⟨areaIndex (1,4,7),true,(429333/1000000)⟩, ⟨areaIndex (1,4,9),false,(177229/200000)⟩,
   ⟨areaIndex (1,4,5),true,(37041/100000)⟩, ⟨areaIndex (1,4,8),false,(94907/1000000)⟩, ⟨areaIndex (1,5,8),true,(324457/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(365329/1000000)⟩, ⟨areaIndex (1,2,8),true,(309581/1000000)⟩, ⟨areaIndex (1,5,9),false,(190111/200000)⟩,
   ⟨areaIndex (1,7,8),true,(243333/1000000)⟩, ⟨areaIndex (1,2,4),false,(31093/62500)⟩, ⟨areaIndex (1,5,7),true,(96593/200000)⟩] ++ state32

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
    (index := areaIndex (1,4,7)) (low := (429333/1000000))
    (high := (53477/125000)) hb34
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppmmpStage0
