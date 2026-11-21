module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLHHHHL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhhhlStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((15979/125000),(953207/4000000)), ((108359/1000000),(268273/1000000)), ((673943/1000000),(26121/31250)), ((34567/50000),(907/1000)), ((108359/1000000),(268273/1000000)), ((52401/62500),(493037/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((67627/125000),(362239/500000)), ((167909/500000),(52243/100000)), ((69159/100000),(26121/31250)), ((39189/62500),(83487/100000)), ((449419/500000),(1)), ((680741/2000000),(556031/1000000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (0,2,6) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (1,5,6) false,
   Bracket.fact (0,4,6) false, Bracket.fact (1,6,8) false, Bracket.fact (1,4,6) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (6,7,8) true,
   Bracket.fact (0,6,7) false, Bracket.fact (0,6,9) false, Bracket.fact (0,3,6) true,
   Bracket.fact (0,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(275987400831/500000000000)⟩, ⟨areaIndex (2,4,5),false,(22499244801/62500000000)⟩, ⟨areaIndex (2,3,4),false,(104880211/125000000)⟩,
   ⟨areaIndex (1,3,9),false,(1010460188019/2000000000000)⟩, ⟨areaIndex (1,3,5),false,(488752810217/500000000000)⟩, ⟨areaIndex (1,3,4),false,(891641/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(60737877831/100000000000)⟩, ⟨areaIndex (1,2,5),false,(358690826981/500000000000)⟩, ⟨areaIndex (1,2,4),false,(727513/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(659854291/1000000000)⟩, ⟨areaIndex (0,4,9),false,(1698275081357/2000000000000)⟩, ⟨areaIndex (0,3,9),false,(1133259/2000000)⟩,
   ⟨areaIndex (0,3,5),false,(429121/500000)⟩, ⟨areaIndex (0,3,4),false,(202776709157/250000000000)⟩, ⟨areaIndex (0,2,8),false,(2180763927/3125000000)⟩,
   ⟨areaIndex (0,2,5),false,(11209069641/15625000000)⟩, ⟨areaIndex (0,2,4),false,(95414335579/125000000000)⟩, ⟨areaIndex (0,2,3),false,(99655986703/125000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(19091953803/50000000000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(5589681951/7812500000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(159381498701/500000000000)⟩, ⟨areaIndex (1,4,8),true,(423317/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(108359/1000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(199739870063/250000000000)⟩, ⟨areaIndex (1,3,4),true,(731727/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(27615620147/200000000000)⟩, ⟨areaIndex (1,2,7),true,(6811564403/50000000000)⟩, ⟨areaIndex (1,2,4),true,(40567/100000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,8),true,(166013205663/400000000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(1466958954341/4000000000000)⟩,
   ⟨areaIndex (0,4,7),true,(1343468009639/4000000000000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),true,(516278187043/2000000000000)⟩, ⟨areaIndex (0,2,8),true,(53104285867/125000000000)⟩, ⟨areaIndex (0,2,7),true,(778581814607/4000000000000)⟩,
   ⟨areaIndex (0,2,5),true,(1617771191951/4000000000000)⟩, ⟨areaIndex (0,2,4),true,(134790835757/250000000000)⟩, ⟨areaIndex (0,2,3),true,(126901068011/250000000000)⟩,
   ⟨areaIndex (0,1,9),true,(11034457483/80000000000)⟩, ⟨areaIndex (0,1,8),true,(17812409851/125000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(108359/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(47223290843/250000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (275987400831/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (22499244801/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (104880211/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (1010460188019/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (488752810217/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (891641/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (60737877831/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (358690826981/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (727513/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (659854291/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (1698275081357/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (1133259/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (429121/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (202776709157/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (2180763927/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (11209069641/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (95414335579/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (99655986703/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (19091953803/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (5589681951/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (159381498701/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) false true
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (423317/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (108359/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (199739870063/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (731727/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true true
      [((-1),[2, 13]), ((1),[1, 13])] (27615620147/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (6811564403/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (40567/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (166013205663/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (1466958954341/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (1343468009639/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (516278187043/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (53104285867/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (778581814607/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (1617771191951/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (134790835757/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (126901068011/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (11034457483/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (17812409851/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (108359/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (47223290843/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,2,3) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,2,8) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,4,6,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,4,6⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 3 1 4 5 6

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 3 2 4 5 6

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 6 1 2 3 4

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 8 1 2 4 6

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 9 2 4 5 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 3 0 2 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 3 2 4 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 3 2 5 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 3 4 5 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 4 0 3 5 6

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 4 2 5 6 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 7 0 3 4 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 3 4 1 2 5 6

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 4 6 0 1 3 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,2,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,4,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,5,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,2,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,4,8) 6

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,2,5) 6

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,4,7) 6

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 0 6 1 2 3 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 5 6 0 2 3 4

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 5 6 0 2 4 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,4,6,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .affine (1,2,5,6)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,2,4) 6

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,5,8) 6

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (0,8,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨0,5,6,8,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,2,5,6)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,3,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (0,5,7) 6

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 0 3 4 5 8 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (1,8,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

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
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 63, 27],⟨areaIndex (0,4,8),false,(625107/1000000)⟩⟩, .regular ⟨.polynomial 1,[13, 64, 27],⟨areaIndex (0,5,8),false,(336121/500000)⟩⟩,
   .regular ⟨.polynomial 2,[54, 50, 39],⟨areaIndex (1,2,3),true,(322231/1000000)⟩⟩, .regular ⟨.polynomial 3,[55, 44, 33],⟨areaIndex (1,2,8),true,(322231/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[69, 59, 67, 65, 3],⟨areaIndex (0,3,6),true,(23417/200000)⟩⟩, .regular ⟨.polynomial 5,[83, 33, 70, 53, 10],⟨areaIndex (0,3,7),true,(131491/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[84, 32, 69, 55, 18],⟨areaIndex (1,3,8),true,(26761/250000)⟩⟩, .regular ⟨.polynomial 7,[77, 36, 69, 46, 20],⟨areaIndex (2,4,5),true,(8837/62500)⟩⟩,
   .regular ⟨.polynomial 8,[70, 27, 66, 28, 7],⟨areaIndex (4,5,9),true,(23417/200000)⟩⟩, .regular ⟨.polynomial 9,[47, 31, 42, 38, 10],⟨areaIndex (3,5,6),true,(6527/31250)⟩⟩,
   .regular ⟨.polynomial 10,[56, 5, 32, 88, 55, 74, 23],⟨areaIndex (1,5,6),true,(14609/125000)⟩⟩, .regular ⟨.polynomial 11,[3, 6, 33, 82, 44, 76, 23],⟨areaIndex (2,4,6),true,(18687/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(18687/125000)⟩, ⟨areaIndex (1,5,6),true,(14609/125000)⟩, ⟨areaIndex (3,5,6),true,(6527/31250)⟩,
   ⟨areaIndex (4,5,9),true,(23417/200000)⟩, ⟨areaIndex (2,4,5),true,(8837/62500)⟩, ⟨areaIndex (1,3,8),true,(26761/250000)⟩,
   ⟨areaIndex (0,3,7),true,(131491/1000000)⟩, ⟨areaIndex (0,3,6),true,(23417/200000)⟩, ⟨areaIndex (1,2,8),true,(322231/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(322231/1000000)⟩, ⟨areaIndex (0,5,8),false,(336121/500000)⟩, ⟨areaIndex (0,4,8),false,(625107/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[9, 73, 51, 87, 65, 7, 17],⟨areaIndex (0,2,6),true,(31853/200000)⟩⟩, .regular ⟨.polynomial 13,[66, 68, 1, 86, 58, 80, 12],⟨areaIndex (1,2,6),true,(39409/250000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 68, 35, 80, 49, 70, 24],⟨areaIndex (2,5,7),true,(59883/500000)⟩⟩, .regular ⟨.polynomial 15,[83, 8, 45, 93, 82, 63, 24],⟨areaIndex (0,7,8),true,(59037/500000)⟩⟩,
   .regular ⟨.polynomial 16,[51, 9, 46, 66, 50, 64, 25],⟨areaIndex (4,7,8),true,(78769/500000)⟩⟩, .regular ⟨.polynomial 17,[2, 10, 47, 66, 49, 65, 26],⟨areaIndex (5,7,8),true,(3717/20000)⟩⟩,
   .regular ⟨.polynomial 18,[38, 65, 37, 67, 9, 11, 23],⟨areaIndex (5,8,9),true,(126489/1000000)⟩⟩, .regular ⟨.polynomial 19,[83, 64, 9, 96, 14, 65, 24],⟨areaIndex (0,5,6),true,(111997/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[53, 64, 51, 66, 52, 65, 28],⟨areaIndex (5,6,8),true,(903/6250)⟩⟩, .regular ⟨.polynomial 21,[86, 51, 48, 89, 84, 56, 20],⟨areaIndex (2,3,7),true,(146043/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[55, 72, 11, 61, 8, 51, 29],⟨areaIndex (3,4,6),true,(114179/500000)⟩⟩, .regular ⟨.polynomial 23,[101, 45, 87, 68, 99, 0, 27],⟨areaIndex (0,4,6),true,(26431/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(26431/250000)⟩, ⟨areaIndex (3,4,6),true,(114179/500000)⟩, ⟨areaIndex (2,3,7),true,(146043/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(903/6250)⟩, ⟨areaIndex (0,5,6),true,(111997/1000000)⟩, ⟨areaIndex (5,8,9),true,(126489/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(3717/20000)⟩, ⟨areaIndex (4,7,8),true,(78769/500000)⟩, ⟨areaIndex (0,7,8),true,(59037/500000)⟩,
   ⟨areaIndex (2,5,7),true,(59883/500000)⟩, ⟨areaIndex (1,2,6),true,(39409/250000)⟩, ⟨areaIndex (0,2,6),true,(31853/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[18, 78, 48],⟨areaIndex (0,3,9),true,(317491/1000000)⟩⟩, .regular ⟨.polynomial 25,[77, 73, 3],⟨areaIndex (1,2,3),true,(187637/500000)⟩⟩,
   .regular ⟨.polynomial 26,[61, 56, 9],⟨areaIndex (2,4,8),true,(171769/500000)⟩⟩, .regular ⟨.polynomial 27,[12, 57, 9],⟨areaIndex (2,5,8),true,(49827/125000)⟩⟩,
   .regular ⟨.polynomial 28,[55, 53, 11],⟨areaIndex (3,4,7),true,(171769/500000)⟩⟩, .regular ⟨.polynomial 29,[55, 52, 10],⟨areaIndex (3,5,9),true,(312489/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[59],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[48, 9, 25, 99, 93, 23, 60],⟨areaIndex (4,5,7),true,(100981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[47, 65, 12, 19, 92, 67, 0],⟨areaIndex (4,6,7),true,(7891/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[48, 66, 13, 20, 92, 6, 53],⟨areaIndex (4,6,8),true,(167601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[48, 64, 18, 102, 9, 70, 57],⟨areaIndex (3,7,9),true,(122917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[47, 61, 92, 98, 109, 83, 78],⟨areaIndex (1,7,8),true,(117463/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(117463/1000000)⟩, ⟨areaIndex (3,7,9),true,(122917/1000000)⟩, ⟨areaIndex (4,6,8),true,(167601/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(7891/62500)⟩, ⟨areaIndex (4,5,7),true,(100981/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (3,5,9),true,(312489/1000000)⟩, ⟨areaIndex (3,4,7),true,(171769/500000)⟩, ⟨areaIndex (2,5,8),true,(49827/125000)⟩,
   ⟨areaIndex (2,4,8),true,(171769/500000)⟩, ⟨areaIndex (1,2,3),true,(187637/500000)⟩, ⟨areaIndex (0,3,9),true,(317491/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[48, 62, 93, 99, 105, 5],⟨areaIndex (2,5,8),false,(41663/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[48, 2, 91, 31, 116, 11, 88],⟨areaIndex (1,2,7),true,(149789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,0,3, false⟩,[37, 4, 93, 14, 103, 101],⟨areaIndex (0,3,6),true,(59489/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,2, false⟩,[38, 5, 94, 15, 118, 92, 35],⟨areaIndex (1,2,6),true,(178287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,3, false⟩,[39, 6, 95, 16, 118, 90, 33],⟨areaIndex (1,3,6),true,(8877/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[39, 20, 96, 21, 115, 84, 5],⟨areaIndex (1,6,7),true,(32077/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[51, 20, 90, 4, 115, 109, 105],⟨areaIndex (0,7,8),true,(37681/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,3,4, false⟩,[50, 76, 32, 3, 93, 82, 72],⟨areaIndex (3,4,6),true,(54743/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,8, true⟩,[51, 77, 33, 4, 88, 17, 64],⟨areaIndex (4,6,8),true,(176637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[51, 75, 9, 7, 91, 37, 65],⟨areaIndex (4,5,7),true,(10471/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[51, 2, 91, 5, 122, 110, 108],⟨areaIndex (0,5,6),true,(31137/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[49, 18, 82, 25, 126, 125, 124],⟨areaIndex (0,1,7),true,(53151/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(53151/500000)⟩, ⟨areaIndex (0,5,6),true,(31137/200000)⟩, ⟨areaIndex (4,5,7),true,(10471/100000)⟩,
   ⟨areaIndex (4,6,8),true,(176637/1000000)⟩, ⟨areaIndex (3,4,6),true,(54743/200000)⟩, ⟨areaIndex (0,7,8),true,(37681/250000)⟩,
   ⟨areaIndex (1,6,7),true,(32077/250000)⟩, ⟨areaIndex (1,3,6),true,(8877/40000)⟩, ⟨areaIndex (1,2,6),true,(178287/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(59489/500000)⟩, ⟨areaIndex (1,2,7),true,(149789/1000000)⟩, ⟨areaIndex (2,5,8),false,(41663/62500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 30, 78, 33, 84, 18, 71],⟨areaIndex (3,7,9),true,(123621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[49, 32, 74, 76, 88, 27],⟨areaIndex (2,3,8),true,(28307/200000)⟩⟩,
   .regular ⟨.polynomial 31,[118, 7, 80],⟨areaIndex (0,2,8),true,(438369/1000000)⟩⟩, .regular ⟨.polynomial 32,[27, 106, 6],⟨areaIndex (0,4,8),true,(375361/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 100, 30],⟨areaIndex (1,2,3),true,(12151/31250)⟩⟩, .regular ⟨.polynomial 33,[13, 42, 86],⟨areaIndex (1,2,5),true,(388159/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[16, 18, 84],⟨areaIndex (1,2,8),true,(90063/250000)⟩⟩, .regular ⟨.polynomial 34,[100, 13, 22],⟨areaIndex (1,4,7),true,(86891/250000)⟩⟩,
   .regular ⟨.polynomial 5,[134, 27, 121, 104, 61],⟨areaIndex (0,3,7),true,(145163/1000000)⟩⟩, .regular ⟨.polynomial 10,[103, 18, 79, 135, 102, 121, 70],⟨areaIndex (1,5,6),true,(937/8000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 11, 96, 133, 4, 19, 62],⟨areaIndex (0,2,6),true,(44311/250000)⟩⟩, .regular ⟨.polynomial 14,[51, 113, 13, 125, 94, 115, 69],⟨areaIndex (2,5,7),true,(61663/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(61663/500000)⟩, ⟨areaIndex (0,2,6),true,(44311/250000)⟩, ⟨areaIndex (1,5,6),true,(937/8000)⟩,
   ⟨areaIndex (0,3,7),true,(145163/1000000)⟩, ⟨areaIndex (1,4,7),true,(86891/250000)⟩, ⟨areaIndex (1,2,8),true,(90063/250000)⟩,
   ⟨areaIndex (1,2,5),true,(388159/1000000)⟩, ⟨areaIndex (1,2,3),true,(12151/31250)⟩, ⟨areaIndex (0,4,8),true,(375361/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(438369/1000000)⟩, ⟨areaIndex (2,3,8),true,(28307/200000)⟩, ⟨areaIndex (3,7,9),true,(123621/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 16,[95, 53, 90, 110, 33, 108, 69],⟨areaIndex (4,7,8),true,(83317/500000)⟩⟩, .regular ⟨.polynomial 17,[1, 54, 91, 110, 33, 109, 70],⟨areaIndex (5,7,8),true,(23599/125000)⟩⟩,
   .regular ⟨.polynomial 23,[140, 84, 126, 107, 138, 18, 66],⟨areaIndex (0,4,6),true,(110039/1000000)⟩⟩, .regular ⟨.polynomial 36,[134, 85, 102, 16, 128, 96, 79],⟨areaIndex (3,5,6),true,(287947/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[37, 17, 12, 97, 13, 86, 80],⟨areaIndex (5,6,8),true,(16921/100000)⟩⟩, .regular ⟨.polynomial 24,[8, 119, 16],⟨areaIndex (0,3,9),true,(45223/125000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 121, 21],⟨areaIndex (0,4,8),true,(94919/250000)⟩⟩, .regular ⟨.polynomial 26,[102, 97, 6],⟨areaIndex (2,4,8),true,(176317/500000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 98, 6],⟨areaIndex (2,5,8),true,(202559/500000)⟩⟩, .regular ⟨.polynomial 28,[96, 94, 8],⟨areaIndex (3,4,7),true,(176317/500000)⟩⟩,
   .regular ⟨.polynomial 39,[17],⟨areaIndex (1,2,5),true,(12151/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[86, 104, 24, 12, 136, 110, 100],⟨areaIndex (3,4,6),true,(15067/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(15067/50000)⟩, ⟨areaIndex (1,2,5),true,(12151/31250)⟩, ⟨areaIndex (3,4,7),true,(176317/500000)⟩,
   ⟨areaIndex (2,5,8),true,(202559/500000)⟩, ⟨areaIndex (2,4,8),true,(176317/500000)⟩, ⟨areaIndex (0,4,8),true,(94919/250000)⟩,
   ⟨areaIndex (0,3,9),true,(45223/125000)⟩, ⟨areaIndex (5,6,8),true,(16921/100000)⟩, ⟨areaIndex (3,5,6),true,(287947/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(110039/1000000)⟩, ⟨areaIndex (5,7,8),true,(23599/125000)⟩, ⟨areaIndex (4,7,8),true,(83317/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[87, 105, 25, 13, 5, 4, 92],⟨areaIndex (4,6,8),true,(186509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[87, 103, 30, 141, 7, 109, 96],⟨areaIndex (3,7,9),true,(6441/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[87, 101, 7, 137, 26, 122, 18],⟨areaIndex (1,7,8),true,(123713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[86, 1, 129, 18, 154, 22, 126],⟨areaIndex (1,2,7),true,(76551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,0,3, false⟩,[75, 3, 131, 13, 141, 139],⟨areaIndex (0,3,6),true,(5981/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[76, 4, 132, 14, 29, 21, 2],⟨areaIndex (1,6,7),true,(7263/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[76, 13, 133, 31, 157, 7, 23],⟨areaIndex (1,2,6),true,(195819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[88, 57, 127, 3, 152, 28, 142],⟨areaIndex (0,7,8),true,(152631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[87, 113, 22, 1, 24, 115, 34],⟨areaIndex (4,6,7),true,(129197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[87, 111, 6, 5, 127, 73, 101],⟨areaIndex (4,5,7),true,(13151/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[84, 12, 117, 60, 115, 18, 104],⟨areaIndex (5,6,7),true,(7163/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[85, 110, 15, 33, 116, 19, 105],⟨areaIndex (5,6,8),true,(43733/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(43733/250000)⟩, ⟨areaIndex (5,6,7),true,(7163/62500)⟩, ⟨areaIndex (4,5,7),true,(13151/125000)⟩,
   ⟨areaIndex (4,6,7),true,(129197/1000000)⟩, ⟨areaIndex (0,7,8),true,(152631/1000000)⟩, ⟨areaIndex (1,2,6),true,(195819/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(7263/50000)⟩, ⟨areaIndex (0,3,6),true,(5981/50000)⟩, ⟨areaIndex (1,2,7),true,(76551/500000)⟩,
   ⟨areaIndex (1,7,8),true,(123713/1000000)⟩, ⟨areaIndex (3,7,9),true,(6441/50000)⟩, ⟨areaIndex (4,6,8),true,(186509/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 31,[152, 4, 114],⟨areaIndex (0,2,8),true,(110069/250000)⟩⟩, .regular ⟨.polynomial 2,[9, 133, 63],⟨areaIndex (1,2,3),true,(78429/200000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 28, 119],⟨areaIndex (1,2,5),true,(50743/125000)⟩⟩, .regular ⟨.polynomial 3,[11, 12, 117],⟨areaIndex (1,2,8),true,(73963/200000)⟩⟩,
   .regular ⟨.polynomial 34,[133, 10, 7],⟨areaIndex (1,4,7),true,(367457/1000000)⟩⟩, .regular ⟨.polynomial 5,[167, 19, 154, 137, 94],⟨areaIndex (0,3,7),true,(14709/100000)⟩⟩,
   .regular ⟨.polynomial 10,[136, 13, 112, 168, 135, 154, 103],⟨areaIndex (1,5,6),true,(117211/1000000)⟩⟩, .regular ⟨.polynomial 11,[83, 14, 113, 162, 124, 156, 103],⟨areaIndex (2,4,6),true,(74957/500000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 45, 130, 167, 5, 15, 96],⟨areaIndex (0,2,6),true,(180203/1000000)⟩⟩, .regular ⟨.polynomial 14,[85, 147, 11, 159, 128, 149, 103],⟨areaIndex (2,5,7),true,(123477/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[129, 87, 124, 144, 26, 142, 103],⟨areaIndex (4,7,8),true,(41979/250000)⟩⟩, .regular ⟨.polynomial 17,[1, 88, 125, 144, 26, 143, 104],⟨areaIndex (5,7,8),true,(189733/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(189733/1000000)⟩, ⟨areaIndex (4,7,8),true,(41979/250000)⟩, ⟨areaIndex (2,5,7),true,(123477/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(180203/1000000)⟩, ⟨areaIndex (2,4,6),true,(74957/500000)⟩, ⟨areaIndex (1,5,6),true,(117211/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(14709/100000)⟩, ⟨areaIndex (1,4,7),true,(367457/1000000)⟩, ⟨areaIndex (1,2,8),true,(73963/200000)⟩,
   ⟨areaIndex (1,2,5),true,(50743/125000)⟩, ⟨areaIndex (1,2,3),true,(78429/200000)⟩, ⟨areaIndex (0,2,8),true,(110069/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[174, 118, 160, 141, 172, 24, 100],⟨areaIndex (0,4,6),true,(28167/250000)⟩⟩, .regular ⟨.polynomial 24,[7, 151, 23],⟨areaIndex (0,3,9),true,(36891/100000)⟩⟩,
   .regular ⟨.polynomial 38,[1, 153, 25],⟨areaIndex (0,4,8),true,(392177/1000000)⟩⟩, .regular ⟨.polynomial 40,[20, 8, 132],⟨areaIndex (1,2,5),true,(40603/100000)⟩⟩,
   .regular ⟨.polynomial 26,[135, 130, 5],⟨areaIndex (2,4,8),true,(88479/250000)⟩⟩, .regular ⟨.polynomial 27,[7, 131, 5],⟨areaIndex (2,5,8),true,(40621/100000)⟩⟩,
   .regular ⟨.polynomial 28,[129, 127, 7],⟨areaIndex (3,4,7),true,(88479/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[118, 136, 56, 10, 4, 2, 123],⟨areaIndex (4,6,8),true,(23551/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[118, 134, 24, 172, 6, 140, 127],⟨areaIndex (3,7,9),true,(129769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[118, 132, 6, 168, 57, 153, 16],⟨areaIndex (1,7,8),true,(125993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[117, 1, 160, 16, 185, 20, 157],⟨areaIndex (1,2,7),true,(153799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,0,3, false⟩,[106, 3, 162, 10, 172, 170],⟨areaIndex (0,3,6),true,(120011/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(120011/1000000)⟩, ⟨areaIndex (1,2,7),true,(153799/1000000)⟩, ⟨areaIndex (1,7,8),true,(125993/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(129769/1000000)⟩, ⟨areaIndex (4,6,8),true,(23551/125000)⟩, ⟨areaIndex (3,4,7),true,(88479/250000)⟩,
   ⟨areaIndex (2,5,8),true,(40621/100000)⟩, ⟨areaIndex (2,4,8),true,(88479/250000)⟩, ⟨areaIndex (1,2,5),true,(40603/100000)⟩,
   ⟨areaIndex (0,4,8),true,(392177/1000000)⟩, ⟨areaIndex (0,3,9),true,(36891/100000)⟩, ⟨areaIndex (0,4,6),true,(28167/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[107, 4, 163, 11, 60, 19, 2],⟨areaIndex (1,6,7),true,(4647/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[107, 25, 164, 62, 188, 9, 21],⟨areaIndex (1,2,6),true,(200413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[119, 88, 158, 3, 183, 25, 173],⟨areaIndex (0,7,8),true,(1529/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[118, 144, 20, 1, 22, 146, 29],⟨areaIndex (4,6,7),true,(13199/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[118, 142, 6, 5, 158, 104, 132],⟨areaIndex (4,5,7),true,(10539/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[115, 140, 12, 63, 146, 49, 135],⟨areaIndex (5,6,8),true,(17523/100000)⟩⟩,
   .regular ⟨.polynomial 31,[182, 3, 144],⟨areaIndex (0,2,8),true,(88109/200000)⟩⟩, .regular ⟨.polynomial 32,[18, 170, 11],⟨areaIndex (0,4,8),true,(98519/250000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 164, 94],⟨areaIndex (1,2,3),true,(196421/500000)⟩⟩, .regular ⟨.polynomial 41,[7, 162, 25],⟨areaIndex (1,2,4),true,(443327/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[11, 12, 148],⟨areaIndex (1,2,8),true,(46599/125000)⟩⟩, .regular ⟨.polynomial 34,[164, 10, 7],⟨areaIndex (1,4,7),true,(186847/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(186847/500000)⟩, ⟨areaIndex (1,2,8),true,(46599/125000)⟩, ⟨areaIndex (1,2,4),true,(443327/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(196421/500000)⟩, ⟨areaIndex (0,4,8),true,(98519/250000)⟩, ⟨areaIndex (0,2,8),true,(88109/200000)⟩,
   ⟨areaIndex (5,6,8),true,(17523/100000)⟩, ⟨areaIndex (4,5,7),true,(10539/100000)⟩, ⟨areaIndex (4,6,7),true,(13199/100000)⟩,
   ⟨areaIndex (0,7,8),true,(1529/10000)⟩, ⟨areaIndex (1,2,6),true,(200413/1000000)⟩, ⟨areaIndex (1,6,7),true,(4647/31250)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 5,[198, 17, 185, 168, 125],⟨areaIndex (0,3,7),true,(73681/500000)⟩⟩, .regular ⟨.polynomial 10,[167, 13, 143, 199, 166, 185, 134],⟨areaIndex (1,5,6),true,(117263/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[114, 14, 144, 193, 155, 187, 134],⟨areaIndex (2,4,6),true,(74989/500000)⟩⟩, .regular ⟨.polynomial 12,[6, 26, 162, 198, 5, 15, 128],⟨areaIndex (0,2,6),true,(36339/200000)⟩⟩,
   .regular ⟨.polynomial 14,[116, 178, 11, 190, 159, 180, 134],⟨areaIndex (2,5,7),true,(123533/1000000)⟩⟩, .regular ⟨.polynomial 16,[160, 118, 155, 175, 24, 173, 134],⟨areaIndex (4,7,8),true,(168097/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 119, 156, 175, 24, 174, 135],⟨areaIndex (5,7,8),true,(23737/125000)⟩⟩, .regular ⟨.polynomial 24,[6, 181, 22],⟨areaIndex (0,3,9),true,(370131/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 6, 161],⟨areaIndex (1,2,5),true,(102669/250000)⟩⟩, .regular ⟨.polynomial 26,[164, 159, 3],⟨areaIndex (2,4,8),true,(354097/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 160, 3],⟨areaIndex (2,5,8),true,(406429/1000000)⟩⟩, .regular ⟨.polynomial 28,[158, 156, 5],⟨areaIndex (3,4,7),true,(354097/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(354097/1000000)⟩, ⟨areaIndex (2,5,8),true,(406429/1000000)⟩, ⟨areaIndex (2,4,8),true,(354097/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(102669/250000)⟩, ⟨areaIndex (0,3,9),true,(370131/1000000)⟩, ⟨areaIndex (5,7,8),true,(23737/125000)⟩,
   ⟨areaIndex (4,7,8),true,(168097/1000000)⟩, ⟨areaIndex (2,5,7),true,(123533/1000000)⟩, ⟨areaIndex (0,2,6),true,(36339/200000)⟩,
   ⟨areaIndex (2,4,6),true,(74989/500000)⟩, ⟨areaIndex (1,5,6),true,(117263/1000000)⟩, ⟨areaIndex (0,3,7),true,(73681/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[147, 165, 85, 8, 16, 2, 152],⟨areaIndex (4,6,8),true,(188693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[147, 163, 22, 201, 5, 169, 156],⟨areaIndex (3,7,9),true,(32483/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[147, 161, 18, 197, 86, 182, 14],⟨areaIndex (1,7,8),true,(126709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[146, 1, 189, 14, 214, 18, 186],⟨areaIndex (1,2,7),true,(30787/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[135, 3, 191, 39, 88, 16, 1],⟨areaIndex (1,6,7),true,(149761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[135, 23, 192, 90, 216, 8, 18],⟨areaIndex (1,2,6),true,(40349/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[147, 116, 186, 2, 211, 23, 201],⟨areaIndex (0,7,8),true,(76469/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[146, 172, 17, 1, 19, 174, 26],⟨areaIndex (4,6,7),true,(132873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[146, 170, 5, 4, 186, 132, 160],⟨areaIndex (4,5,7),true,(105447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[143, 168, 11, 91, 174, 77, 163],⟨areaIndex (5,6,8),true,(21909/125000)⟩⟩,
   .regular ⟨.polynomial 31,[210, 3, 172],⟨areaIndex (0,2,8),true,(440583/1000000)⟩⟩, .regular ⟨.polynomial 32,[46, 198, 10],⟨areaIndex (0,4,8),true,(394361/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(394361/1000000)⟩, ⟨areaIndex (0,2,8),true,(440583/1000000)⟩, ⟨areaIndex (5,6,8),true,(21909/125000)⟩,
   ⟨areaIndex (4,5,7),true,(105447/1000000)⟩, ⟨areaIndex (4,6,7),true,(132873/1000000)⟩, ⟨areaIndex (0,7,8),true,(76469/500000)⟩,
   ⟨areaIndex (1,2,6),true,(40349/200000)⟩, ⟨areaIndex (1,6,7),true,(149761/1000000)⟩, ⟨areaIndex (1,2,7),true,(30787/200000)⟩,
   ⟨areaIndex (1,7,8),true,(126709/1000000)⟩, ⟨areaIndex (3,7,9),true,(32483/250000)⟩, ⟨areaIndex (4,6,8),true,(188693/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 2,[8, 192, 122],⟨areaIndex (1,2,3),true,(196489/500000)⟩⟩, .regular ⟨.polynomial 41,[7, 190, 22],⟨areaIndex (1,2,4),true,(444723/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 24, 179],⟨areaIndex (1,2,5),true,(51501/125000)⟩⟩, .regular ⟨.polynomial 3,[11, 12, 177],⟨areaIndex (1,2,8),true,(93411/250000)⟩⟩,
   .regular ⟨.polynomial 34,[193, 11, 8],⟨areaIndex (1,4,7),true,(187817/500000)⟩⟩, .regular ⟨.polynomial 5,[227, 17, 214, 197, 154],⟨areaIndex (0,3,7),true,(737/5000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 53, 189, 225, 4, 42, 155],⟨areaIndex (0,2,6),true,(1819/10000)⟩⟩, .regular ⟨.polynomial 14,[143, 205, 10, 217, 186, 207, 161],⟨areaIndex (2,5,7),true,(2471/20000)⟩⟩,
   .regular ⟨.polynomial 16,[187, 145, 182, 202, 22, 200, 161],⟨areaIndex (4,7,8),true,(168123/1000000)⟩⟩, .regular ⟨.polynomial 17,[1, 146, 183, 202, 22, 201, 162],⟨areaIndex (5,7,8),true,(18993/100000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 208, 20],⟨areaIndex (0,3,9),true,(92583/250000)⟩⟩, .regular ⟨.polynomial 26,[190, 185, 2],⟨areaIndex (2,4,8),true,(354123/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(354123/1000000)⟩, ⟨areaIndex (0,3,9),true,(92583/250000)⟩, ⟨areaIndex (5,7,8),true,(18993/100000)⟩,
   ⟨areaIndex (4,7,8),true,(168123/1000000)⟩, ⟨areaIndex (2,5,7),true,(2471/20000)⟩, ⟨areaIndex (0,2,6),true,(1819/10000)⟩,
   ⟨areaIndex (0,3,7),true,(737/5000)⟩, ⟨areaIndex (1,4,7),true,(187817/500000)⟩, ⟨areaIndex (1,2,8),true,(93411/250000)⟩,
   ⟨areaIndex (1,2,5),true,(51501/125000)⟩, ⟨areaIndex (1,2,4),true,(444723/1000000)⟩, ⟨areaIndex (1,2,3),true,(196489/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 27,[4, 186, 2],⟨areaIndex (2,5,8),true,(5081/12500)⟩⟩, .regular ⟨.polynomial 28,[184, 182, 4],⟨areaIndex (3,4,7),true,(354123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[173, 191, 111, 7, 14, 2, 178],⟨areaIndex (4,6,8),true,(2949/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[173, 189, 20, 227, 4, 195, 182],⟨areaIndex (3,7,9),true,(129959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[173, 187, 16, 223, 112, 208, 11],⟨areaIndex (1,7,8),true,(126931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[172, 1, 215, 11, 240, 16, 212],⟨areaIndex (1,2,7),true,(153961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[161, 3, 217, 65, 114, 13, 1],⟨areaIndex (1,6,7),true,(150089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[161, 21, 218, 116, 242, 16, 15],⟨areaIndex (1,2,6),true,(202127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[173, 142, 212, 2, 237, 21, 227],⟨areaIndex (0,7,8),true,(152943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[172, 198, 43, 1, 16, 200, 24],⟨areaIndex (4,6,7),true,(133147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[172, 196, 5, 4, 212, 158, 186],⟨areaIndex (4,5,7),true,(13183/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[169, 194, 11, 117, 200, 103, 189],⟨areaIndex (5,6,8),true,(87639/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(87639/500000)⟩, ⟨areaIndex (4,5,7),true,(13183/125000)⟩, ⟨areaIndex (4,6,7),true,(133147/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(152943/1000000)⟩, ⟨areaIndex (1,2,6),true,(202127/1000000)⟩, ⟨areaIndex (1,6,7),true,(150089/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(153961/1000000)⟩, ⟨areaIndex (1,7,8),true,(126931/1000000)⟩, ⟨areaIndex (3,7,9),true,(129959/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(2949/15625)⟩, ⟨areaIndex (3,4,7),true,(354123/1000000)⟩, ⟨areaIndex (2,5,8),true,(5081/12500)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 31,[236, 3, 198],⟨areaIndex (0,2,8),true,(110147/250000)⟩⟩, .regular ⟨.polynomial 32,[72, 224, 10],⟨areaIndex (0,4,8),true,(98601/250000)⟩⟩,
   .regular ⟨.polynomial 42,[123, 225, 2],⟨areaIndex (0,5,8),true,(423963/1000000)⟩⟩, .regular ⟨.polynomial 43,[6, 225, 189],⟨areaIndex (0,8,9),true,(338943/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 220, 150],⟨areaIndex (1,2,3),true,(98251/250000)⟩⟩, .regular ⟨.polynomial 41,[9, 218, 50],⟨areaIndex (1,2,4),true,(89021/200000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 52, 207],⟨areaIndex (1,2,5),true,(41239/100000)⟩⟩, .regular ⟨.polynomial 3,[13, 14, 205],⟨areaIndex (1,2,8),true,(93473/250000)⟩⟩,
   .regular ⟨.polynomial 34,[221, 13, 10],⟨areaIndex (1,4,7),true,(94059/250000)⟩⟩, .regular ⟨.polynomial 44,[130, 5, 233, 232, 175],⟨areaIndex (0,6,9),true,(87253/500000)⟩⟩,
   .regular ⟨.polynomial 5,[256, 20, 243, 226, 183],⟨areaIndex (0,3,7),true,(73703/500000)⟩⟩, .regular ⟨.polynomial 12,[6, 82, 218, 254, 5, 71, 184],⟨areaIndex (0,2,6),true,(90977/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(90977/500000)⟩, ⟨areaIndex (0,3,7),true,(73703/500000)⟩, ⟨areaIndex (0,6,9),true,(87253/500000)⟩,
   ⟨areaIndex (1,4,7),true,(94059/250000)⟩, ⟨areaIndex (1,2,8),true,(93473/250000)⟩, ⟨areaIndex (1,2,5),true,(41239/100000)⟩,
   ⟨areaIndex (1,2,4),true,(89021/200000)⟩, ⟨areaIndex (1,2,3),true,(98251/250000)⟩, ⟨areaIndex (0,8,9),true,(338943/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(423963/1000000)⟩, ⟨areaIndex (0,4,8),true,(98601/250000)⟩, ⟨areaIndex (0,2,8),true,(110147/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 14,[172, 234, 13, 246, 215, 236, 190],⟨areaIndex (2,5,7),true,(24711/200000)⟩⟩, .regular ⟨.polynomial 16,[216, 174, 211, 231, 25, 229, 190],⟨areaIndex (4,7,8),true,(84063/500000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 175, 212, 231, 25, 230, 191],⟨areaIndex (5,7,8),true,(94969/500000)⟩⟩, .regular ⟨.polynomial 45,[3, 136, 216],⟨areaIndex (0,2,5),true,(430639/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 238, 24],⟨areaIndex (0,3,9),true,(74073/200000)⟩⟩, .regular ⟨.polynomial 26,[220, 215, 3],⟨areaIndex (2,4,8),true,(177063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[201, 219, 139, 6, 16, 0, 206],⟨areaIndex (4,6,8),true,(94371/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[201, 217, 22, 255, 2, 223, 210],⟨areaIndex (3,7,9),true,(129963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[201, 215, 18, 251, 140, 236, 11],⟨areaIndex (1,7,8),true,(127/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[201, 215, 18, 252, 5, 158],⟨areaIndex (2,5,8),false,(663769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[201, 2, 244, 11, 269, 17, 241],⟨areaIndex (1,2,7),true,(76983/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[190, 4, 246, 94, 143, 14, 2],⟨areaIndex (1,6,7),true,(150191/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(150191/1000000)⟩, ⟨areaIndex (1,2,7),true,(76983/500000)⟩, ⟨areaIndex (2,5,8),false,(663769/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(127/1000)⟩, ⟨areaIndex (3,7,9),true,(129963/1000000)⟩, ⟨areaIndex (4,6,8),true,(94371/500000)⟩,
   ⟨areaIndex (2,4,8),true,(177063/500000)⟩, ⟨areaIndex (0,3,9),true,(74073/200000)⟩, ⟨areaIndex (0,2,5),true,(430639/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(94969/500000)⟩, ⟨areaIndex (4,7,8),true,(84063/500000)⟩, ⟨areaIndex (2,5,7),true,(24711/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[190, 24, 247, 145, 271, 17, 16],⟨areaIndex (1,2,6),true,(202237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[202, 171, 241, 2, 266, 24, 256],⟨areaIndex (0,7,8),true,(9559/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[201, 227, 72, 1, 17, 229, 27],⟨areaIndex (4,6,7),true,(133231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[201, 225, 6, 4, 241, 187, 215],⟨areaIndex (4,5,7),true,(10547/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[199, 8, 236, 244, 271, 88, 18],⟨areaIndex (0,6,7),true,(4519/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[199, 224, 11, 147, 230, 133, 219],⟨areaIndex (5,6,8),true,(175279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[8, 15, 228, 17, 213, 196],⟨areaIndex (0,5,7),false,(608467/1000000)⟩⟩, .regular ⟨.polynomial 46,[20, 253, 11],⟨areaIndex (0,3,9),true,(370369/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[103, 255, 13],⟨areaIndex (0,4,8),true,(39441/100000)⟩⟩, .regular ⟨.polynomial 47,[2, 4, 118],⟨areaIndex (0,5,6),false,(95221/250000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 250, 180],⟨areaIndex (1,2,3),true,(393009/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 248, 80],⟨areaIndex (1,2,4),true,(89043/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(89043/200000)⟩, ⟨areaIndex (1,2,3),true,(393009/1000000)⟩, ⟨areaIndex (0,5,6),false,(95221/250000)⟩,
   ⟨areaIndex (0,4,8),true,(39441/100000)⟩, ⟨areaIndex (0,3,9),true,(370369/1000000)⟩, ⟨areaIndex (0,5,7),false,(608467/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(175279/1000000)⟩, ⟨areaIndex (0,6,7),true,(4519/40000)⟩, ⟨areaIndex (4,5,7),true,(10547/100000)⟩,
   ⟨areaIndex (4,6,7),true,(133231/1000000)⟩, ⟨areaIndex (0,7,8),true,(9559/62500)⟩, ⟨areaIndex (1,2,6),true,(202237/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 33,[11, 82, 237],⟨areaIndex (1,2,5),true,(33/80)⟩⟩, .regular ⟨.polynomial 3,[14, 16, 235],⟨areaIndex (1,2,8),true,(186983/500000)⟩⟩,
   .regular ⟨.polynomial 34,[251, 14, 11],⟨areaIndex (1,4,7),true,(188211/500000)⟩⟩, .regular ⟨.polynomial 48,[227, 7, 226, 271, 198, 270, 220],⟨areaIndex (5,8,9),true,(135463/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 111, 247, 283, 4, 100, 213],⟨areaIndex (0,2,6),true,(18197/100000)⟩⟩, .regular ⟨.polynomial 16,[244, 202, 239, 259, 23, 257, 218],⟨areaIndex (4,7,8),true,(168127/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[245, 240, 0],⟨areaIndex (2,4,8),true,(354127/1000000)⟩⟩, .regular ⟨.polynomial 28,[238, 236, 1],⟨areaIndex (3,4,7),true,(354127/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[238, 235, 4],⟨areaIndex (3,5,9),true,(321463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[228, 246, 166, 4, 12, 2, 233],⟨areaIndex (4,6,8),true,(188743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[228, 244, 20, 282, 14, 250, 237],⟨areaIndex (3,7,9),true,(32491/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[228, 242, 14, 278, 167, 263, 8],⟨areaIndex (1,7,8),true,(127021/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(127021/1000000)⟩, ⟨areaIndex (3,7,9),true,(32491/250000)⟩, ⟨areaIndex (4,6,8),true,(188743/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(321463/1000000)⟩, ⟨areaIndex (3,4,7),true,(354127/1000000)⟩, ⟨areaIndex (2,4,8),true,(354127/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(168127/1000000)⟩, ⟨areaIndex (0,2,6),true,(18197/100000)⟩, ⟨areaIndex (5,8,9),true,(135463/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(188211/500000)⟩, ⟨areaIndex (1,2,8),true,(186983/500000)⟩, ⟨areaIndex (1,2,5),true,(33/80)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[215, 2, 271, 119, 168, 9, 0],⟨areaIndex (1,6,7),true,(150223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[18, 134, 20, 170, 17, 4, 2],⟨areaIndex (3,6,9),true,(210801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[216, 20, 273, 171, 297, 13, 12],⟨areaIndex (1,2,6),true,(202269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[226, 252, 97, 0, 12, 254, 23],⟨areaIndex (4,6,7),true,(66629/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[226, 250, 4, 29, 266, 212, 240],⟨areaIndex (4,5,7),true,(105471/1000000)⟩⟩, .regular ⟨.polynomial 32,[124, 276, 7],⟨areaIndex (0,4,8),true,(394411/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 100, 255],⟨areaIndex (1,2,5),true,(103133/250000)⟩⟩, .regular ⟨.polynomial 3,[32, 7, 253],⟨areaIndex (1,2,8),true,(373987/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[269, 7, 4],⟨areaIndex (1,4,7),true,(376481/1000000)⟩⟩, .regular ⟨.polynomial 5,[303, 13, 290, 273, 230],⟨areaIndex (0,3,7),true,(147407/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[0, 280, 11],⟨areaIndex (0,3,9),true,(370371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[240, 254, 5, 290, 179, 275, 2],⟨areaIndex (1,7,8),true,(31757/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(31757/250000)⟩, ⟨areaIndex (0,3,9),true,(370371/1000000)⟩, ⟨areaIndex (0,3,7),true,(147407/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(376481/1000000)⟩, ⟨areaIndex (1,2,8),true,(373987/1000000)⟩, ⟨areaIndex (1,2,5),true,(103133/250000)⟩,
   ⟨areaIndex (0,4,8),true,(394411/1000000)⟩, ⟨areaIndex (4,5,7),true,(105471/1000000)⟩, ⟨areaIndex (4,6,7),true,(66629/500000)⟩,
   ⟨areaIndex (1,2,6),true,(202269/1000000)⟩, ⟨areaIndex (3,6,9),true,(210801/1000000)⟩, ⟨areaIndex (1,6,7),true,(150223/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[227, 14, 283, 131, 180, 3, 0],⟨areaIndex (1,6,7),true,(150233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[227, 31, 284, 182, 308, 6, 5],⟨areaIndex (1,2,6),true,(202279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[237, 263, 108, 0, 5, 265, 9],⟨areaIndex (4,6,7),true,(66633/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[237, 261, 3, 40, 277, 223, 251],⟨areaIndex (4,5,7),true,(1648/15625)⟩⟩,
   .regular ⟨.polynomial 33,[2, 110, 265],⟨areaIndex (1,2,5),true,(206271/500000)⟩⟩, .regular ⟨.polynomial 3,[42, 5, 263],⟨areaIndex (1,2,8),true,(186997/500000)⟩⟩,
   .regular ⟨.polynomial 34,[279, 5, 3],⟨areaIndex (1,4,7),true,(376499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[248, 262, 13, 298, 187, 283, 0],⟨areaIndex (1,7,8),true,(12703/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[235, 22, 291, 139, 188, 1, 0],⟨areaIndex (1,6,7),true,(37559/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[235, 39, 292, 190, 316, 4, 3],⟨areaIndex (1,2,6),true,(101141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[245, 271, 116, 0, 3, 273, 6],⟨areaIndex (4,6,7),true,(133269/1000000)⟩⟩, .regular ⟨.polynomial 34,[284, 2, 0],⟨areaIndex (1,4,7),true,(75301/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(75301/200000)⟩, ⟨areaIndex (4,6,7),true,(133269/1000000)⟩, ⟨areaIndex (1,2,6),true,(101141/500000)⟩,
   ⟨areaIndex (1,6,7),true,(37559/250000)⟩, ⟨areaIndex (1,7,8),true,(12703/100000)⟩, ⟨areaIndex (1,4,7),true,(376499/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(186997/500000)⟩, ⟨areaIndex (1,2,5),true,(206271/500000)⟩, ⟨areaIndex (4,5,7),true,(1648/15625)⟩,
   ⟨areaIndex (4,6,7),true,(66633/500000)⟩, ⟨areaIndex (1,2,6),true,(202279/1000000)⟩, ⟨areaIndex (1,6,7),true,(150233/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 49,[4, 280, 258],⟨areaIndex (1,8,9),true,(31303/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[254, 268, 19, 304, 193, 289, 1],⟨areaIndex (1,7,8),true,(127031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,9, false⟩,[240, 44, 297, 195, 314, 284, 1],⟨areaIndex (1,6,9),true,(25541/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(25541/100000)⟩, ⟨areaIndex (1,7,8),true,(127031/1000000)⟩, ⟨areaIndex (1,8,9),true,(31303/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(120011/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(370371/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(31137/200000)⟩,
   ⟨areaIndex (0,5,6),false,(95221/250000)⟩, ⟨areaIndex (0,6,7),true,(4519/40000)⟩, ⟨areaIndex (0,6,9),true,(87253/500000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(727513/1000000)⟩, ⟨areaIndex (1,2,6),true,(101141/500000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,6,9),true,(25541/100000)⟩,
   ⟨areaIndex (1,7,8),true,(127031/1000000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(15067/50000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(210801/1000000)⟩]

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
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  have hb12 := replay_sound hs hx hr hb11 steps11_checked
  have hb13 := replay_sound hs hx hr hb12 steps12_checked
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  have hb15 := replay_sound hs hx hr hb14 steps14_checked
  have hb16 := replay_sound hs hx hr hb15 steps15_checked
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hsub : exported.all (state20.contains) = true := by decide +kernel
  intro e he
  exact hb21 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhhhlStage0
