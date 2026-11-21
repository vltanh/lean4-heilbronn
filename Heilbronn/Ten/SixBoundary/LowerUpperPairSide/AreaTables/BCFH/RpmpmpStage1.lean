module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rpmpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((24537/200000),(156863/250000)), ((21201/200000),(104079/200000)), ((347/500),(172631/200000)), ((13333/31250),(79659/100000)), ((347/500),(172631/200000)), ((99579/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((236181/1000000),(130441/200000)), ((287477/1000000),(652601/1000000)), ((184423/1000000),(136941/250000)), ((275321/500000),(111541/125000)), ((856721/1000000),(1)), ((24547/200000),(124603/250000))]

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
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) false,
   Bracket.fact (1,4,7) true, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(81487241/125000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(172631/200000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (1,4,5),false,(172631/200000)⟩, ⟨areaIndex (1,2,4),false,(15143/20000)⟩,
   ⟨areaIndex (0,5,9),false,(175463/200000)⟩, ⟨areaIndex (0,4,9),false,(8772803/10000000)⟩, ⟨areaIndex (0,4,5),false,(30290353153/40000000000)⟩,
   ⟨areaIndex (0,3,8),false,(713583756267/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(175463/200000)⟩, ⟨areaIndex (0,3,4),false,(333179563/500000000)⟩,
   ⟨areaIndex (0,2,5),false,(30290353153/40000000000)⟩, ⟨areaIndex (0,2,4),false,(172631/200000)⟩, ⟨areaIndex (0,2,3),false,(77344431039/100000000000)⟩,
   ⟨areaIndex (0,1,4),false,(4596627797/6250000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(87280940191/200000000000)⟩, ⟨areaIndex (2,3,4),true,(27369/200000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(516414529/2500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,4),true,(34721/200000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(101902302757/1000000000000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(166820437/500000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(30981489171/200000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (81487241/125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (172631/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (172631/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (15143/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (175463/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (8772803/10000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (30290353153/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (713583756267/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (175463/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (333179563/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (30290353153/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (172631/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (77344431039/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (4596627797/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (87280940191/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (27369/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (516414529/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (34721/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (101902302757/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (347/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (166820437/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (30981489171/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,2,3,4,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,1,3,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 3 1 2 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 7 2 3 4 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (0,4,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,2,7,8)

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (3,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def terms14 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation15 : Relation := .fan (0,4,5) 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (1,2,8) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (3,4,5) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨2,0,1,5,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨2,1,3,8,9⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 2 3 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .six 1 7 2 4 5 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hs,
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 24, 19],⟨areaIndex (2,4,8),false,(98231/200000)⟩⟩, .regular ⟨.polynomial 1,[45, 40, 44, 41, 12],⟨areaIndex (0,2,7),true,(71711/500000)⟩⟩,
   .regular ⟨.polynomial 2,[49, 34, 47, 38, 17],⟨areaIndex (1,2,5),true,(109709/1000000)⟩⟩, .regular ⟨.polynomial 3,[46, 29, 44, 31, 17],⟨areaIndex (2,4,9),true,(101477/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 30, 38, 32, 5],⟨areaIndex (1,2,3),true,(5897/62500)⟩⟩, .regular ⟨.polynomial 5,[41, 24, 35, 30, 9],⟨areaIndex (2,4,8),true,(60757/250000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 25, 36, 28, 10],⟨areaIndex (3,4,8),true,(56219/500000)⟩⟩, .regular ⟨.polynomial 7,[4, 26, 39, 31, 9],⟨areaIndex (1,5,8),true,(14759/62500)⟩⟩,
   .regular ⟨.polynomial 8,[50, 27, 46, 32, 7],⟨areaIndex (0,5,8),true,(105657/1000000)⟩⟩, .regular ⟨.polynomial 9,[32, 55, 38, 53, 44, 49, 18],⟨areaIndex (1,2,7),true,(100033/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[31, 8, 6, 50, 36, 49, 13],⟨areaIndex (0,7,9),true,(51347/500000)⟩⟩, .regular ⟨.polynomial 11,[49, 2, 30],⟨areaIndex (0,4,5),true,(291657/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(291657/1000000)⟩, ⟨areaIndex (0,7,9),true,(51347/500000)⟩, ⟨areaIndex (1,2,7),true,(100033/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(105657/1000000)⟩, ⟨areaIndex (1,5,8),true,(14759/62500)⟩, ⟨areaIndex (3,4,8),true,(56219/500000)⟩,
   ⟨areaIndex (2,4,8),true,(60757/250000)⟩, ⟨areaIndex (1,2,3),true,(5897/62500)⟩, ⟨areaIndex (2,4,9),true,(101477/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(109709/1000000)⟩, ⟨areaIndex (0,2,7),true,(71711/500000)⟩, ⟨areaIndex (2,4,8),false,(98231/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[2, 41, 35],⟨areaIndex (1,2,8),true,(286033/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 33, 32],⟨areaIndex (3,4,5),true,(149219/500000)⟩⟩,
   .regular ⟨.polynomial 14,[2],⟨areaIndex (0,2,5),true,(291657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[23, 34, 6, 53, 22, 21],⟨areaIndex (0,8,9),false,(384783/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 32, 5, 53, 63, 3, 50],⟨areaIndex (1,2,7),true,(118759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[21, 36, 9, 47, 64, 30, 29],⟨areaIndex (0,2,8),false,(362953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[22, 37, 10, 48, 13, 46, 45],⟨areaIndex (2,3,8),true,(216539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[23, 38, 11, 49, 52, 5],⟨areaIndex (3,4,8),true,(118721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[22, 39, 44, 14, 64, 31, 30],⟨areaIndex (0,3,8),false,(339327/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[23, 40, 45, 15, 6, 9],⟨areaIndex (0,5,8),true,(125697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[24, 41, 46, 16, 23, 22],⟨areaIndex (2,8,9),false,(93971/200000)⟩⟩, .regular ⟨.polynomial 15,[61, 1, 42],⟨areaIndex (0,4,5),true,(311697/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(311697/1000000)⟩, ⟨areaIndex (2,8,9),false,(93971/200000)⟩, ⟨areaIndex (0,5,8),true,(125697/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(339327/500000)⟩, ⟨areaIndex (3,4,8),true,(118721/1000000)⟩, ⟨areaIndex (2,3,8),true,(216539/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(362953/500000)⟩, ⟨areaIndex (1,2,7),true,(118759/1000000)⟩, ⟨areaIndex (0,8,9),false,(384783/500000)⟩,
   ⟨areaIndex (0,2,5),true,(291657/1000000)⟩, ⟨areaIndex (3,4,5),true,(149219/500000)⟩, ⟨areaIndex (1,2,8),true,(286033/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 16,[7, 53, 47],⟨areaIndex (1,2,8),true,(304759/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 45, 44],⟨areaIndex (3,4,5),true,(304721/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[73, 50, 11, 1, 8],⟨areaIndex (1,2,5),true,(158191/1000000)⟩⟩, .regular ⟨.polynomial 19,[2, 53, 61, 8, 4],⟨areaIndex (1,2,3),true,(51591/500000)⟩⟩,
   .regular ⟨.polynomial 6,[61, 47, 58, 2, 32],⟨areaIndex (3,4,8),true,(7547/62500)⟩⟩, .regular ⟨.polynomial 20,[14, 48, 5, 53, 31],⟨areaIndex (0,5,8),true,(5287/40000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 49, 62, 54, 32],⟨areaIndex (1,5,8),true,(241367/1000000)⟩⟩, .regular ⟨.polynomial 21,[59, 48, 5, 54, 58, 49, 33],⟨areaIndex (3,7,8),true,(23649/250000)⟩⟩,
   .regular ⟨.polynomial 11,[70, 2, 51],⟨areaIndex (0,4,5),true,(12727/40000)⟩⟩, .regular ⟨.polynomial 13,[4, 53, 52],⟨areaIndex (3,4,5),true,(4793/15625)⟩⟩,
   .regular ⟨.polynomial 14,[1],⟨areaIndex (0,2,5),true,(12727/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[14, 3, 72, 75, 82, 7, 10],⟨areaIndex (1,2,7),true,(123413/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(123413/1000000)⟩, ⟨areaIndex (0,2,5),true,(12727/40000)⟩, ⟨areaIndex (3,4,5),true,(4793/15625)⟩,
   ⟨areaIndex (0,4,5),true,(12727/40000)⟩, ⟨areaIndex (3,7,8),true,(23649/250000)⟩, ⟨areaIndex (1,5,8),true,(241367/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(5287/40000)⟩, ⟨areaIndex (3,4,8),true,(7547/62500)⟩, ⟨areaIndex (1,2,3),true,(51591/500000)⟩,
   ⟨areaIndex (1,2,5),true,(158191/1000000)⟩, ⟨areaIndex (3,4,5),true,(304721/1000000)⟩, ⟨areaIndex (1,2,8),true,(304759/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[40, 55, 5, 66, 8, 64, 63],⟨areaIndex (2,3,8),true,(220303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[41, 56, 6, 67, 70, 3],⟨areaIndex (3,4,8),true,(1897/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[40, 57, 62, 32, 3, 5],⟨areaIndex (0,5,8),true,(68563/500000)⟩⟩, .regular ⟨.polynomial 15,[77, 0, 58],⟨areaIndex (0,4,5),true,(161563/500000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 69, 63],⟨areaIndex (1,2,8),true,(309413/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 61, 60],⟨areaIndex (3,4,5),true,(19213/62500)⟩⟩,
   .regular ⟨.polynomial 18,[89, 66, 7, 1, 24],⟨areaIndex (1,2,5),true,(42841/250000)⟩⟩, .regular ⟨.polynomial 19,[2, 69, 77, 6, 20],⟨areaIndex (1,2,3),true,(6553/62500)⟩⟩,
   .regular ⟨.polynomial 6,[77, 63, 74, 2, 48],⟨areaIndex (3,4,8),true,(6081/50000)⟩⟩, .regular ⟨.polynomial 20,[10, 64, 5, 69, 47],⟨areaIndex (0,5,8),true,(69363/500000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 65, 78, 70, 48],⟨areaIndex (1,5,8),true,(242787/1000000)⟩⟩, .regular ⟨.polynomial 21,[75, 64, 5, 70, 74, 65, 49],⟨areaIndex (3,7,8),true,(18977/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(18977/200000)⟩, ⟨areaIndex (1,5,8),true,(242787/1000000)⟩, ⟨areaIndex (0,5,8),true,(69363/500000)⟩,
   ⟨areaIndex (3,4,8),true,(6081/50000)⟩, ⟨areaIndex (1,2,3),true,(6553/62500)⟩, ⟨areaIndex (1,2,5),true,(42841/250000)⟩,
   ⟨areaIndex (3,4,5),true,(19213/62500)⟩, ⟨areaIndex (1,2,8),true,(309413/1000000)⟩, ⟨areaIndex (0,4,5),true,(161563/500000)⟩,
   ⟨areaIndex (0,5,8),true,(68563/500000)⟩, ⟨areaIndex (3,4,8),true,(1897/15625)⟩, ⟨areaIndex (2,3,8),true,(220303/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 11,[86, 2, 67],⟨areaIndex (0,4,5),true,(162363/500000)⟩⟩, .regular ⟨.polynomial 13,[4, 69, 68],⟨areaIndex (3,4,5),true,(15381/50000)⟩⟩,
   .regular ⟨.polynomial 14,[1],⟨areaIndex (0,2,5),true,(162363/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[30, 3, 88, 91, 98, 7, 10],⟨areaIndex (1,2,7),true,(124279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[56, 71, 5, 82, 8, 80, 79],⟨areaIndex (2,3,8),true,(110509/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[57, 72, 6, 83, 86, 3],⟨areaIndex (3,4,8),true,(121689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[56, 73, 78, 48, 3, 5],⟨areaIndex (0,5,8),true,(139949/1000000)⟩⟩, .regular ⟨.polynomial 15,[93, 0, 74],⟨areaIndex (0,4,5),true,(325949/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 85, 79],⟨areaIndex (1,2,8),true,(310279/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 77, 76],⟨areaIndex (3,4,5),true,(307689/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[105, 82, 7, 1, 40],⟨areaIndex (1,2,5),true,(10909/62500)⟩⟩, .regular ⟨.polynomial 19,[2, 85, 93, 6, 36],⟨areaIndex (1,2,3),true,(105161/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(105161/1000000)⟩, ⟨areaIndex (1,2,5),true,(10909/62500)⟩, ⟨areaIndex (3,4,5),true,(307689/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(310279/1000000)⟩, ⟨areaIndex (0,4,5),true,(325949/1000000)⟩, ⟨areaIndex (0,5,8),true,(139949/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(121689/1000000)⟩, ⟨areaIndex (2,3,8),true,(110509/500000)⟩, ⟨areaIndex (1,2,7),true,(124279/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(162363/500000)⟩, ⟨areaIndex (3,4,5),true,(15381/50000)⟩, ⟨areaIndex (0,4,5),true,(162363/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 6,[93, 79, 90, 2, 64],⟨areaIndex (3,4,8),true,(121711/1000000)⟩⟩, .regular ⟨.polynomial 20,[10, 80, 5, 85, 63],⟨areaIndex (0,5,8),true,(17543/125000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 81, 94, 86, 64],⟨areaIndex (1,5,8),true,(243129/1000000)⟩⟩, .regular ⟨.polynomial 21,[91, 80, 5, 86, 90, 81, 65],⟨areaIndex (3,7,8),true,(23729/250000)⟩⟩,
   .regular ⟨.polynomial 11,[102, 2, 83],⟨areaIndex (0,4,5),true,(40793/125000)⟩⟩, .regular ⟨.polynomial 13,[4, 85, 84],⟨areaIndex (3,4,5),true,(307711/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[1],⟨areaIndex (0,2,5),true,(40793/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[46, 3, 104, 107, 114, 7, 10],⟨areaIndex (1,2,7),true,(124441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[72, 87, 5, 98, 8, 96, 95],⟨areaIndex (2,3,8),true,(110577/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[73, 88, 6, 99, 102, 3],⟨areaIndex (3,4,8),true,(60859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[72, 89, 94, 64, 3, 5],⟨areaIndex (0,5,8),true,(70323/500000)⟩⟩, .regular ⟨.polynomial 15,[109, 0, 90],⟨areaIndex (0,4,5),true,(163323/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(163323/500000)⟩, ⟨areaIndex (0,5,8),true,(70323/500000)⟩, ⟨areaIndex (3,4,8),true,(60859/500000)⟩,
   ⟨areaIndex (2,3,8),true,(110577/500000)⟩, ⟨areaIndex (1,2,7),true,(124441/1000000)⟩, ⟨areaIndex (0,2,5),true,(40793/125000)⟩,
   ⟨areaIndex (3,4,5),true,(307711/1000000)⟩, ⟨areaIndex (0,4,5),true,(40793/125000)⟩, ⟨areaIndex (3,7,8),true,(23729/250000)⟩,
   ⟨areaIndex (1,5,8),true,(243129/1000000)⟩, ⟨areaIndex (0,5,8),true,(17543/125000)⟩, ⟨areaIndex (3,4,8),true,(121711/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[4, 101, 95],⟨areaIndex (1,2,8),true,(310441/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 93, 92],⟨areaIndex (3,4,5),true,(153859/500000)⟩⟩,
   .regular ⟨.polynomial 18,[121, 98, 7, 1, 56],⟨areaIndex (1,2,5),true,(43827/250000)⟩⟩, .regular ⟨.polynomial 19,[2, 101, 109, 6, 52],⟨areaIndex (1,2,3),true,(5261/50000)⟩⟩,
   .regular ⟨.polynomial 6,[109, 95, 106, 2, 80],⟨areaIndex (3,4,8),true,(3043/25000)⟩⟩, .regular ⟨.polynomial 20,[10, 96, 5, 101, 79],⟨areaIndex (0,5,8),true,(17593/125000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 97, 110, 102, 80],⟨areaIndex (1,5,8),true,(243211/1000000)⟩⟩, .regular ⟨.polynomial 21,[107, 96, 5, 102, 106, 97, 81],⟨areaIndex (3,7,8),true,(94919/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[118, 2, 99],⟨areaIndex (0,4,5),true,(40843/125000)⟩⟩, .regular ⟨.polynomial 13,[4, 101, 100],⟨areaIndex (3,4,5),true,(7693/25000)⟩⟩,
   .regular ⟨.polynomial 14,[1],⟨areaIndex (0,2,5),true,(40843/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[62, 3, 120, 123, 130, 7, 10],⟨areaIndex (1,2,7),true,(124471/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(124471/1000000)⟩, ⟨areaIndex (0,2,5),true,(40843/125000)⟩, ⟨areaIndex (3,4,5),true,(7693/25000)⟩,
   ⟨areaIndex (0,4,5),true,(40843/125000)⟩, ⟨areaIndex (3,7,8),true,(94919/1000000)⟩, ⟨areaIndex (1,5,8),true,(243211/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(17593/125000)⟩, ⟨areaIndex (3,4,8),true,(3043/25000)⟩, ⟨areaIndex (1,2,3),true,(5261/50000)⟩,
   ⟨areaIndex (1,2,5),true,(43827/250000)⟩, ⟨areaIndex (3,4,5),true,(153859/500000)⟩, ⟨areaIndex (1,2,8),true,(310441/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[88, 103, 5, 114, 8, 112, 111],⟨areaIndex (2,3,8),true,(11059/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[89, 104, 6, 115, 118, 3],⟨areaIndex (3,4,8),true,(121721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[88, 105, 110, 80, 3, 5],⟨areaIndex (0,5,8),true,(140819/1000000)⟩⟩, .regular ⟨.polynomial 15,[125, 0, 106],⟨areaIndex (0,4,5),true,(326819/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 117, 111],⟨areaIndex (1,2,8),true,(310471/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 109, 108],⟨areaIndex (3,4,5),true,(307721/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[137, 114, 7, 1, 72],⟨areaIndex (1,2,5),true,(175493/1000000)⟩⟩, .regular ⟨.polynomial 19,[2, 117, 125, 6, 68],⟨areaIndex (1,2,3),true,(105231/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 111, 4, 116, 94],⟨areaIndex (0,5,8),true,(140843/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 112, 125, 117, 95],⟨areaIndex (1,5,8),true,(243231/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[132, 1, 113],⟨areaIndex (0,4,5),true,(326843/1000000)⟩⟩, .regular ⟨.polynomial 14,[0],⟨areaIndex (0,2,5),true,(326843/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(326843/1000000)⟩, ⟨areaIndex (0,4,5),true,(326843/1000000)⟩, ⟨areaIndex (1,5,8),true,(243231/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(140843/1000000)⟩, ⟨areaIndex (1,2,3),true,(105231/1000000)⟩, ⟨areaIndex (1,2,5),true,(175493/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(307721/1000000)⟩, ⟨areaIndex (1,2,8),true,(310471/1000000)⟩, ⟨areaIndex (0,4,5),true,(326819/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(140819/1000000)⟩, ⟨areaIndex (3,4,8),true,(121721/1000000)⟩, ⟨areaIndex (2,3,8),true,(11059/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[6],⟨areaIndex (2,3,5),false,(692279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[76, 17, 134, 137, 144, 5, 8],⟨areaIndex (1,2,7),true,(124477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[102, 117, 4, 128, 6, 126, 125],⟨areaIndex (2,3,8),true,(44237/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[101, 118, 123, 93, 3, 4],⟨areaIndex (0,5,8),true,(140861/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[138, 0, 119],⟨areaIndex (0,4,5),true,(326861/1000000)⟩⟩, .regular ⟨.polynomial 16,[3, 130, 124],⟨areaIndex (1,2,8),true,(310477/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[0, 128, 136, 3, 79],⟨areaIndex (1,2,3),true,(105233/1000000)⟩⟩, .regular ⟨.polynomial 20,[7, 122, 2, 127, 105],⟨areaIndex (0,5,8),true,(140867/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[142, 0, 123],⟨areaIndex (0,4,5),true,(326867/1000000)⟩⟩, .regular ⟨.polynomial 14,[0],⟨areaIndex (0,2,5),true,(326867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[85, 26, 143, 146, 153, 3, 4],⟨areaIndex (1,2,7),true,(62239/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[109, 126, 131, 101, 1, 2],⟨areaIndex (0,5,8),true,(17609/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(17609/125000)⟩, ⟨areaIndex (1,2,7),true,(62239/500000)⟩, ⟨areaIndex (0,2,5),true,(326867/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(326867/1000000)⟩, ⟨areaIndex (0,5,8),true,(140867/1000000)⟩, ⟨areaIndex (1,2,3),true,(105233/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(310477/1000000)⟩, ⟨areaIndex (0,4,5),true,(326861/1000000)⟩, ⟨areaIndex (0,5,8),true,(140861/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(44237/200000)⟩, ⟨areaIndex (1,2,7),true,(124477/1000000)⟩, ⟨areaIndex (2,3,5),false,(692279/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 15,[146, 0, 127],⟨areaIndex (0,4,5),true,(40859/125000)⟩⟩, .regular ⟨.polynomial 16,[2, 138, 132],⟨areaIndex (1,2,8),true,(155239/500000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 129, 1, 134, 112],⟨areaIndex (0,5,8),true,(140873/1000000)⟩⟩, .regular ⟨.polynomial 23,[136, 140, 130, 4, 135, 142, 110],⟨areaIndex (1,5,7),true,(207807/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[150, 1, 131],⟨areaIndex (0,4,5),true,(326873/1000000)⟩⟩, .regular ⟨.polynomial 14,[0],⟨areaIndex (0,2,5),true,(326873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[116, 133, 138, 108, 0, 1],⟨areaIndex (0,5,8),true,(70437/500000)⟩⟩, .regular ⟨.polynomial 15,[153, 0, 134],⟨areaIndex (0,4,5),true,(163437/500000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 135, 0, 140, 118],⟨areaIndex (0,5,8),true,(1127/8000)⟩⟩, .regular ⟨.polynomial 11,[155, 0, 136],⟨areaIndex (0,4,5),true,(523/1600)⟩⟩,
   .regular ⟨.polynomial 14,[0],⟨areaIndex (0,2,5),true,(523/1600)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(523/1600)⟩, ⟨areaIndex (0,4,5),true,(523/1600)⟩, ⟨areaIndex (0,5,8),true,(1127/8000)⟩,
   ⟨areaIndex (0,4,5),true,(163437/500000)⟩, ⟨areaIndex (0,5,8),true,(70437/500000)⟩, ⟨areaIndex (0,2,5),true,(326873/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(326873/1000000)⟩, ⟨areaIndex (1,5,7),true,(207807/1000000)⟩, ⟨areaIndex (0,5,8),true,(140873/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(155239/500000)⟩, ⟨areaIndex (0,4,5),true,(40859/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(523/1600)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(15143/20000)⟩, ⟨areaIndex (1,2,8),true,(155239/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(207807/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),false,(692279/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(98231/200000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state9.contains) = true := by decide +kernel
  intro e he
  exact hb10 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmpStage1
