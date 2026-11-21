module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpppmmmpHH-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmphhStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((12657/100000),(16849/31250)), ((106473/1000000),(238667/500000)), ((330867/500000),(26289/31250)), ((85301/200000),(712369/1000000)), ((330867/500000),(26289/31250)), ((1533549/2000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((321391/1000000),(17103/25000)), ((21957/100000),(564659/1000000)), ((437631/1000000),(125659/200000)), ((172873/250000),(17789/20000)), ((170477/200000),(1)), ((12657/100000),(395803/1000000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(280448593431/1000000000000)⟩, ⟨areaIndex (3,4,5),false,(32467283521/62500000000)⟩, ⟨areaIndex (2,5,9),false,(300091151201/500000000000)⟩,
   ⟨areaIndex (2,5,8),false,(1169922207003/2000000000000)⟩, ⟨areaIndex (2,4,8),false,(403617/1000000)⟩, ⟨areaIndex (2,4,5),false,(26289/31250)⟩,
   ⟨areaIndex (2,3,8),false,(460514723707/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(404832393923/500000000000)⟩, ⟨areaIndex (1,5,9),false,(935669332819/1000000000000)⟩,
   ⟨areaIndex (1,4,9),false,(82324761523/100000000000)⟩, ⟨areaIndex (1,4,5),false,(26289/31250)⟩, ⟨areaIndex (1,3,9),false,(523427223073/1000000000000)⟩,
   ⟨areaIndex (1,3,5),false,(969375064537/1000000000000)⟩, ⟨areaIndex (1,3,4),false,(131341081439/200000000000)⟩, ⟨areaIndex (1,2,8),false,(522836499/800000000)⟩,
   ⟨areaIndex (1,2,5),false,(29391/40000)⟩, ⟨areaIndex (1,2,4),false,(29391/40000)⟩, ⟨areaIndex (1,2,3),false,(20937237279/40000000000)⟩,
   ⟨areaIndex (0,5,9),false,(87343/100000)⟩, ⟨areaIndex (0,5,8),false,(10975434037/20000000000)⟩, ⟨areaIndex (0,4,9),false,(87343/100000)⟩,
   ⟨areaIndex (0,4,5),false,(2296160127/3125000000)⟩, ⟨areaIndex (0,3,9),false,(585799/1000000)⟩, ⟨areaIndex (0,3,5),false,(87343/100000)⟩,
   ⟨areaIndex (0,3,4),false,(67495281271/100000000000)⟩, ⟨areaIndex (0,2,8),false,(72129457239/100000000000)⟩, ⟨areaIndex (0,2,7),false,(28445660217/62500000000)⟩,
   ⟨areaIndex (0,2,5),false,(2296160127/3125000000)⟩, ⟨areaIndex (0,2,4),false,(26289/31250)⟩, ⟨areaIndex (0,2,3),false,(21402281089/31250000000)⟩,
   ⟨areaIndex (0,1,9),false,(104780699671/200000000000)⟩, ⟨areaIndex (0,1,4),false,(10524137243/15625000000)⟩, ⟨areaIndex (0,1,3),false,(310921363067/500000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(199908848799/500000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(571530691/5000000000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(200601257249/1000000000000)⟩, ⟨areaIndex (2,3,5),true,(30032716479/62500000000)⟩,
   ⟨areaIndex (2,3,4),true,(4961/31250)⟩, ⟨areaIndex (1,5,8),true,(36296205291/125000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(1064465951289/2000000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(604352298487/1000000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(48767577923/100000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(9847718911/31250000000)⟩, ⟨areaIndex (0,2,8),true,(42094325103/125000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(150614959671/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(330867/500000)⟩, ⟨areaIndex (0,2,3),true,(32504718729/100000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (280448593431/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (32467283521/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (300091151201/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (1169922207003/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (403617/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (26289/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (460514723707/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (404832393923/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (935669332819/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (82324761523/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (26289/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (523427223073/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (969375064537/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (131341081439/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (522836499/800000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (29391/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (29391/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (20937237279/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (87343/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (10975434037/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (87343/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (2296160127/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (585799/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (87343/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (67495281271/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (72129457239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (28445660217/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (2296160127/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (26289/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (21402281089/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (104780699671/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (10524137243/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (310921363067/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (199908848799/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (571530691/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (200601257249/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (30032716479/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (4961/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (36296205291/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (1064465951289/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (604352298487/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (48767577923/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (9847718911/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (42094325103/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (150614959671/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (330867/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (32504718729/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 4 2 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 5 0 3 4 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,4,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,2,4,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,5,7,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (4,5,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,1,3) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,3,9) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (0,4,5) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,5,8) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,5,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 1 7 0 2 4 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 3 7 0 1 4 5

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 5 7 2 3 4 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 5 8 2 3 4 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 7 9 2 3 4 5

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,2,3,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (1,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 1 7 2 3 4 9

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (0,2,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 4 8 0 1 3 5

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,4,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,2,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (1,5,7,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hbox hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[56, 54, 40],⟨areaIndex (1,3,4),true,(150153/500000)⟩⟩, .regular ⟨.polynomial 1,[75, 56, 74, 0, 13],⟨areaIndex (0,1,4),true,(36399/200000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 56, 58, 57, 15],⟨areaIndex (1,5,7),true,(80479/500000)⟩⟩, .regular ⟨.polynomial 3,[54, 46, 51, 50, 10],⟨areaIndex (2,4,9),true,(67209/500000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 46, 53, 49, 7],⟨areaIndex (2,3,7),true,(1692/15625)⟩⟩, .regular ⟨.polynomial 5,[52, 47, 51, 50, 8],⟨areaIndex (2,4,7),true,(125121/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[76, 42, 69, 53, 27],⟨areaIndex (2,4,8),true,(34319/200000)⟩⟩, .regular ⟨.polynomial 7,[70, 42, 69, 43, 28],⟨areaIndex (4,8,9),true,(11233/100000)⟩⟩,
   .regular ⟨.polynomial 8,[75, 44, 71, 52, 12],⟨areaIndex (0,5,8),true,(141879/1000000)⟩⟩, .regular ⟨.polynomial 9,[54, 62, 51, 64, 53, 63, 25],⟨areaIndex (5,7,8),true,(7153/62500)⟩⟩,
   .regular ⟨.polynomial 10,[76, 55, 50, 79, 75, 57, 17],⟨areaIndex (0,4,7),true,(68587/500000)⟩⟩, .regular ⟨.polynomial 11,[74, 2, 47],⟨areaIndex (0,4,5),true,(327879/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(327879/1000000)⟩, ⟨areaIndex (0,4,7),true,(68587/500000)⟩, ⟨areaIndex (5,7,8),true,(7153/62500)⟩,
   ⟨areaIndex (0,5,8),true,(141879/1000000)⟩, ⟨areaIndex (4,8,9),true,(11233/100000)⟩, ⟨areaIndex (2,4,8),true,(34319/200000)⟩,
   ⟨areaIndex (2,4,7),true,(125121/1000000)⟩, ⟨areaIndex (2,3,7),true,(1692/15625)⟩, ⟨areaIndex (2,4,9),true,(67209/500000)⟩,
   ⟨areaIndex (1,5,7),true,(80479/500000)⟩, ⟨areaIndex (0,1,4),true,(36399/200000)⟩, ⟨areaIndex (1,3,4),true,(150153/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[71, 66, 6],⟨areaIndex (1,2,4),true,(311121/1000000)⟩⟩, .regular ⟨.polynomial 13,[18, 6, 49],⟨areaIndex (2,5,8),false,(576653/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[59, 56, 4],⟨areaIndex (2,5,8),true,(9389/31250)⟩⟩, .regular ⟨.polynomial 15,[51, 49, 5],⟨areaIndex (4,5,7),true,(9389/31250)⟩⟩,
   .regular ⟨.polynomial 16,[63],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .support 17 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [1, 18] ⟨areaIndex (3,5,7),true,(147881/1000000)⟩,
   .regular ⟨.polynomial 18,[6],⟨areaIndex (0,2,5),true,(327879/1000000)⟩⟩, .regular ⟨.polynomial 19,[60],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 20,[67],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[53, 77, 86, 93, 12, 73, 58],⟨areaIndex (5,7,8),true,(129827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[51, 17, 87, 90, 10, 69, 63],⟨areaIndex (4,5,7),true,(343081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[52, 18, 88, 91, 86, 16, 62],⟨areaIndex (4,7,8),true,(12959/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(12959/125000)⟩, ⟨areaIndex (4,5,7),true,(343081/1000000)⟩, ⟨areaIndex (5,7,8),true,(129827/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(327879/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(147881/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,7),true,(9389/31250)⟩,
   ⟨areaIndex (2,5,8),true,(9389/31250)⟩, ⟨areaIndex (2,5,8),false,(576653/1000000)⟩, ⟨areaIndex (1,2,4),true,(311121/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[52, 18, 13, 92, 88, 72, 62],⟨areaIndex (3,7,9),true,(15083/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[50, 67, 86, 93, 87, 21, 17],⟨areaIndex (4,7,9),true,(163573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,5, false⟩,[47, 62, 17, 89, 99, 36],⟨areaIndex (1,5,8),false,(154131/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[48, 63, 18, 90, 98, 78, 77],⟨areaIndex (2,3,8),true,(110263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[48, 2, 88, 17, 103, 15, 86],⟨areaIndex (1,2,7),true,(1816/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[41, 11, 26, 85, 87, 77, 72],⟨areaIndex (2,7,9),true,(27711/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 12, 75, 25, 105, 104, 103],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[36, 67, 16, 24, 12, 19],⟨areaIndex (0,5,8),true,(153347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[18, 10, 74, 77, 82, 4],⟨areaIndex (2,3,7),true,(56531/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[19, 11, 75, 78, 80, 26],⟨areaIndex (2,4,7),true,(139599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[20, 12, 76, 79, 85, 75, 73],⟨areaIndex (3,4,7),true,(689/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[21, 13, 77, 80, 15, 72],⟨areaIndex (3,5,7),false,(473443/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(473443/1000000)⟩, ⟨areaIndex (3,4,7),true,(689/5000)⟩, ⟨areaIndex (2,4,7),true,(139599/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(56531/500000)⟩, ⟨areaIndex (0,5,8),true,(153347/1000000)⟩, ⟨areaIndex (0,1,7),true,(116991/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(27711/250000)⟩, ⟨areaIndex (1,2,7),true,(1816/15625)⟩, ⟨areaIndex (2,3,8),true,(110263/500000)⟩,
   ⟨areaIndex (1,5,8),false,(154131/250000)⟩, ⟨areaIndex (4,7,9),true,(163573/1000000)⟩, ⟨areaIndex (3,7,9),true,(15083/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[37, 72, 73, 75, 110, 34, 109],⟨areaIndex (0,1,8),true,(142231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[38, 73, 74, 76, 108, 107, 18],⟨areaIndex (0,2,8),true,(385829/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[80, 14],⟨areaIndex (2,4,5),true,(351761/500000)⟩⟩, .regular ⟨.polynomial 22,[8, 104, 95],⟨areaIndex (0,1,3),true,(302991/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[105, 100, 15],⟨areaIndex (0,3,9),true,(38333/125000)⟩⟩, .regular ⟨.polynomial 24,[104, 9, 77],⟨areaIndex (0,4,5),true,(339347/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[87, 84, 20],⟨areaIndex (2,5,8),true,(315827/1000000)⟩⟩, .regular ⟨.polynomial 26,[88, 13, 76],⟨areaIndex (2,5,9),true,(74211/250000)⟩⟩,
   .regular ⟨.polynomial 27,[114, 89, 25, 10, 49],⟨areaIndex (0,2,7),true,(127563/1000000)⟩⟩, .regular ⟨.polynomial 3,[96, 1, 93, 6, 25],⟨areaIndex (2,4,9),true,(31221/200000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 88, 39, 91, 32],⟨areaIndex (2,4,7),true,(70567/500000)⟩⟩, .regular ⟨.polynomial 6,[117, 83, 110, 8, 68],⟨areaIndex (2,4,8),true,(108/625)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(108/625)⟩, ⟨areaIndex (2,4,7),true,(70567/500000)⟩, ⟨areaIndex (2,4,9),true,(31221/200000)⟩,
   ⟨areaIndex (0,2,7),true,(127563/1000000)⟩, ⟨areaIndex (2,5,9),true,(74211/250000)⟩, ⟨areaIndex (2,5,8),true,(315827/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(339347/1000000)⟩, ⟨areaIndex (0,3,9),true,(38333/125000)⟩, ⟨areaIndex (0,1,3),true,(302991/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(351761/500000)⟩, ⟨areaIndex (0,2,8),true,(385829/1000000)⟩, ⟨areaIndex (0,1,8),true,(142231/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[29, 84, 6, 5, 53],⟨areaIndex (0,5,8),true,(81823/500000)⟩⟩, .regular ⟨.polynomial 29,[10, 18, 7, 20, 30, 103, 77],⟨areaIndex (1,5,7),true,(180967/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[116, 95, 15, 31, 115, 11, 30],⟨areaIndex (0,4,7),true,(97029/500000)⟩⟩, .regular ⟨.polynomial 30,[106, 116, 9, 107, 124, 16, 15],⟨areaIndex (0,1,4),true,(7931/40000)⟩⟩,
   .regular ⟨.polynomial 31,[103, 85, 90, 97, 100, 29, 35],⟨areaIndex (3,5,7),true,(90391/500000)⟩⟩, .regular ⟨.polynomial 32,[91, 10, 7, 90, 101, 89, 32],⟨areaIndex (5,8,9),true,(34339/200000)⟩⟩,
   .regular ⟨.polynomial 33,[105, 87, 95, 24, 15, 29, 34],⟨areaIndex (4,7,9),true,(45277/250000)⟩⟩, .regular ⟨.polynomial 34,[10, 120, 22],⟨areaIndex (0,2,3),true,(2669/8000)⟩⟩,
   .regular ⟨.polynomial 11,[119, 7, 92],⟨areaIndex (0,4,5),true,(174823/500000)⟩⟩, .regular ⟨.polynomial 12,[28, 111, 10],⟨areaIndex (1,2,4),true,(175179/500000)⟩⟩,
   .regular ⟨.polynomial 13,[63, 10, 94],⟨areaIndex (2,5,8),false,(71931/125000)⟩⟩, .regular ⟨.polynomial 16,[20],⟨areaIndex (2,4,9),false,(148239/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(148239/500000)⟩, ⟨areaIndex (2,5,8),false,(71931/125000)⟩, ⟨areaIndex (1,2,4),true,(175179/500000)⟩,
   ⟨areaIndex (0,4,5),true,(174823/500000)⟩, ⟨areaIndex (0,2,3),true,(2669/8000)⟩, ⟨areaIndex (4,7,9),true,(45277/250000)⟩,
   ⟨areaIndex (5,8,9),true,(34339/200000)⟩, ⟨areaIndex (3,5,7),true,(90391/500000)⟩, ⟨areaIndex (0,1,4),true,(7931/40000)⟩,
   ⟨areaIndex (0,4,7),true,(97029/500000)⟩, ⟨areaIndex (1,5,7),true,(180967/1000000)⟩, ⟨areaIndex (0,5,8),true,(81823/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[16],⟨areaIndex (4,5,9),false,(175789/250000)⟩⟩, .regular ⟨.polynomial 18,[4],⟨areaIndex (0,2,5),true,(174823/500000)⟩⟩,
   .regular ⟨.polynomial 20,[23],⟨areaIndex (2,3,4),false,(148239/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[92, 30, 128, 18, 6, 24, 104],⟨areaIndex (4,5,7),true,(348309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[93, 31, 129, 19, 127, 16, 103],⟨areaIndex (4,7,8),true,(25959/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[94, 32, 130, 20, 16, 22, 102],⟨areaIndex (5,7,8),true,(3373/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[94, 19, 15, 21, 25, 114, 104],⟨areaIndex (3,7,9),true,(25769/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[88, 103, 18, 130, 36, 121, 17],⟨areaIndex (1,7,8),true,(10717/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[89, 104, 19, 131, 12, 119, 118],⟨areaIndex (2,3,8),true,(55403/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[89, 14, 129, 18, 144, 11, 127],⟨areaIndex (1,2,7),true,(60201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[86, 23, 124, 0, 33, 32, 133],⟨areaIndex (0,7,8),true,(139519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[83, 18, 21, 127, 129, 119, 27],⟨areaIndex (2,7,9),true,(28139/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(28139/250000)⟩, ⟨areaIndex (0,7,8),true,(139519/1000000)⟩, ⟨areaIndex (1,2,7),true,(60201/500000)⟩,
   ⟨areaIndex (2,3,8),true,(55403/250000)⟩, ⟨areaIndex (1,7,8),true,(10717/100000)⟩, ⟨areaIndex (3,7,9),true,(25769/200000)⟩,
   ⟨areaIndex (5,7,8),true,(3373/25000)⟩, ⟨areaIndex (4,7,8),true,(25959/250000)⟩, ⟨areaIndex (4,5,7),true,(348309/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(148239/500000)⟩, ⟨areaIndex (0,2,5),true,(174823/500000)⟩, ⟨areaIndex (4,5,9),false,(175789/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[52, 19, 117, 39, 147, 32, 145],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[78, 109, 30, 25, 11, 16],⟨areaIndex (0,5,8),true,(169919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[15, 8, 116, 119, 124, 5],⟨areaIndex (2,3,7),true,(56737/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[16, 9, 117, 120, 36, 27],⟨areaIndex (2,4,7),true,(1133/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[17, 10, 118, 121, 127, 117, 115],⟨areaIndex (3,4,7),true,(34619/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[18, 11, 119, 122, 57, 114],⟨areaIndex (3,5,7),false,(118231/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[79, 114, 115, 117, 38, 26, 151],⟨areaIndex (0,1,8),true,(467/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[80, 115, 116, 118, 23, 149, 17],⟨areaIndex (0,2,8),true,(395233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[81, 116, 117, 119, 13, 25, 113],⟨areaIndex (7,8,9),true,(11519/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[20, 27, 73, 117, 101, 99],⟨areaIndex (0,8,9),false,(75791/100000)⟩⟩,
   .regular ⟨.polynomial 21,[124, 17],⟨areaIndex (2,4,5),true,(351843/500000)⟩⟩, .regular ⟨.polynomial 22,[10, 148, 139],⟨areaIndex (0,1,3),true,(153043/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(153043/500000)⟩, ⟨areaIndex (2,4,5),true,(351843/500000)⟩, ⟨areaIndex (0,8,9),false,(75791/100000)⟩,
   ⟨areaIndex (7,8,9),true,(11519/100000)⟩, ⟨areaIndex (0,2,8),true,(395233/1000000)⟩, ⟨areaIndex (0,1,8),true,(467/3125)⟩,
   ⟨areaIndex (3,5,7),false,(118231/250000)⟩, ⟨areaIndex (3,4,7),true,(34619/250000)⟩, ⟨areaIndex (2,4,7),true,(1133/8000)⟩,
   ⟨areaIndex (2,3,7),true,(56737/500000)⟩, ⟨areaIndex (0,5,8),true,(169919/1000000)⟩, ⟨areaIndex (0,1,7),true,(60043/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[149, 144, 17],⟨areaIndex (0,3,9),true,(62969/200000)⟩⟩, .regular ⟨.polynomial 24,[148, 11, 121],⟨areaIndex (0,4,5),true,(355919/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 18, 128],⟨areaIndex (1,2,8),true,(80143/250000)⟩⟩, .regular ⟨.polynomial 0,[143, 141, 10],⟨areaIndex (1,3,4),true,(81119/250000)⟩⟩,
   .regular ⟨.polynomial 25,[133, 130, 22],⟨areaIndex (2,5,8),true,(8023/25000)⟩⟩, .regular ⟨.polynomial 26,[134, 17, 122],⟨areaIndex (2,5,9),true,(74639/250000)⟩⟩,
   .regular ⟨.polynomial 27,[160, 135, 28, 14, 95],⟨areaIndex (0,2,7),true,(132017/1000000)⟩⟩, .regular ⟨.polynomial 3,[142, 1, 139, 8, 71],⟨areaIndex (2,4,9),true,(156503/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 134, 44, 137, 33],⟨areaIndex (2,4,7),true,(141651/1000000)⟩⟩, .regular ⟨.polynomial 6,[163, 129, 156, 10, 114],⟨areaIndex (2,4,8),true,(172821/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[32, 130, 8, 5, 99],⟨areaIndex (0,5,8),true,(174429/1000000)⟩⟩, .regular ⟨.polynomial 29,[12, 22, 9, 25, 33, 149, 123],⟨areaIndex (1,5,7),true,(95021/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(95021/500000)⟩, ⟨areaIndex (0,5,8),true,(174429/1000000)⟩, ⟨areaIndex (2,4,8),true,(172821/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(141651/1000000)⟩, ⟨areaIndex (2,4,9),true,(156503/1000000)⟩, ⟨areaIndex (0,2,7),true,(132017/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(74639/250000)⟩, ⟨areaIndex (2,5,8),true,(8023/25000)⟩, ⟨areaIndex (1,3,4),true,(81119/250000)⟩,
   ⟨areaIndex (1,2,8),true,(80143/250000)⟩, ⟨areaIndex (0,4,5),true,(355919/1000000)⟩, ⟨areaIndex (0,3,9),true,(62969/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 37,[134, 26, 4, 152, 144, 150, 33],⟨areaIndex (1,7,9),true,(1813/15625)⟩⟩, .regular ⟨.polynomial 10,[163, 142, 20, 35, 162, 14, 77],⟨areaIndex (0,4,7),true,(198567/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[153, 163, 12, 154, 171, 21, 20],⟨areaIndex (0,1,4),true,(40377/200000)⟩⟩, .regular ⟨.polynomial 31,[150, 132, 137, 144, 147, 35, 39],⟨areaIndex (3,5,7),true,(47057/250000)⟩⟩,
   .regular ⟨.polynomial 32,[138, 11, 8, 137, 148, 136, 37],⟨areaIndex (5,8,9),true,(178931/1000000)⟩⟩, .regular ⟨.polynomial 33,[152, 134, 142, 29, 18, 34, 81],⟨areaIndex (4,7,9),true,(94891/500000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 167, 27],⟨areaIndex (0,2,3),true,(338491/1000000)⟩⟩, .regular ⟨.polynomial 11,[166, 8, 139],⟨areaIndex (0,4,5),true,(360429/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[109, 10, 140],⟨areaIndex (2,5,8),false,(575427/1000000)⟩⟩, .regular ⟨.polynomial 16,[22],⟨areaIndex (2,4,9),false,(148157/500000)⟩⟩,
   .regular ⟨.polynomial 35,[16],⟨areaIndex (4,5,9),false,(175361/250000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (0,2,5),true,(360429/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(360429/1000000)⟩, ⟨areaIndex (4,5,9),false,(175361/250000)⟩, ⟨areaIndex (2,4,9),false,(148157/500000)⟩,
   ⟨areaIndex (2,5,8),false,(575427/1000000)⟩, ⟨areaIndex (0,4,5),true,(360429/1000000)⟩, ⟨areaIndex (0,2,3),true,(338491/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(94891/500000)⟩, ⟨areaIndex (5,8,9),true,(178931/1000000)⟩, ⟨areaIndex (3,5,7),true,(47057/250000)⟩,
   ⟨areaIndex (0,1,4),true,(40377/200000)⟩, ⟨areaIndex (0,4,7),true,(198567/1000000)⟩, ⟨areaIndex (1,7,9),true,(1813/15625)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 20,[25],⟨areaIndex (2,3,4),false,(148157/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[138, 34, 174, 18, 5, 26, 150],⟨areaIndex (4,5,7),true,(4377/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[139, 35, 175, 19, 173, 16, 149],⟨areaIndex (4,7,8),true,(103839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[140, 36, 176, 20, 16, 22, 148],⟨areaIndex (5,7,8),true,(137441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[140, 19, 14, 21, 27, 160, 150],⟨areaIndex (3,7,9),true,(65177/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[134, 149, 18, 176, 40, 167, 17],⟨areaIndex (1,7,8),true,(10871/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[135, 150, 19, 177, 11, 165, 164],⟨areaIndex (2,3,8),true,(55557/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[33, 34, 175, 44, 190, 28, 173],⟨areaIndex (1,2,7),true,(30231/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[132, 23, 170, 0, 37, 36, 179],⟨areaIndex (0,7,8),true,(71067/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[129, 17, 21, 173, 175, 165, 27],⟨areaIndex (2,7,9),true,(1409/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[126, 151, 21, 22, 30, 159, 156],⟨areaIndex (3,4,7),true,(139073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[99, 19, 164, 44, 194, 35, 192],⟨areaIndex (0,1,7),true,(24097/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(24097/200000)⟩, ⟨areaIndex (3,4,7),true,(139073/1000000)⟩, ⟨areaIndex (2,7,9),true,(1409/12500)⟩,
   ⟨areaIndex (0,7,8),true,(71067/500000)⟩, ⟨areaIndex (1,2,7),true,(30231/250000)⟩, ⟨areaIndex (2,3,8),true,(55557/250000)⟩,
   ⟨areaIndex (1,7,8),true,(10871/100000)⟩, ⟨areaIndex (3,7,9),true,(65177/500000)⟩, ⟨areaIndex (5,7,8),true,(137441/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(103839/1000000)⟩, ⟨areaIndex (4,5,7),true,(4377/12500)⟩, ⟨areaIndex (2,3,4),false,(148157/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[125, 156, 31, 26, 12, 16],⟨areaIndex (0,5,8),true,(88671/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[16, 9, 163, 166, 148, 140],⟨areaIndex (0,5,7),false,(292979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,5, false⟩,[17, 10, 164, 167, 137, 95],⟨areaIndex (1,5,7),false,(59691/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,8, false⟩,[18, 11, 165, 168, 137, 175],⟨areaIndex (1,7,8),false,(197683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[19, 12, 166, 169, 174, 9],⟨areaIndex (2,3,7),true,(56789/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[20, 13, 167, 170, 42, 31],⟨areaIndex (2,4,7),true,(7083/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[21, 14, 168, 171, 106, 163],⟨areaIndex (3,5,7),false,(94583/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[128, 163, 164, 166, 43, 28, 200],⟨areaIndex (0,1,8),true,(150641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[129, 164, 165, 167, 25, 198, 20],⟨areaIndex (0,2,8),true,(400287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[130, 165, 166, 168, 16, 27, 162],⟨areaIndex (7,8,9),true,(117013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[23, 29, 122, 166, 150, 148],⟨areaIndex (0,8,9),false,(189407/250000)⟩⟩, .regular ⟨.polynomial 21,[173, 20],⟨areaIndex (2,4,5),true,(703689/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(703689/1000000)⟩, ⟨areaIndex (0,8,9),false,(189407/250000)⟩, ⟨areaIndex (7,8,9),true,(117013/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(400287/1000000)⟩, ⟨areaIndex (0,1,8),true,(150641/1000000)⟩, ⟨areaIndex (3,5,7),false,(94583/200000)⟩,
   ⟨areaIndex (2,4,7),true,(7083/50000)⟩, ⟨areaIndex (2,3,7),true,(56789/500000)⟩, ⟨areaIndex (1,7,8),false,(197683/500000)⟩,
   ⟨areaIndex (1,5,7),false,(59691/100000)⟩, ⟨areaIndex (0,5,7),false,(292979/500000)⟩, ⟨areaIndex (0,5,8),true,(88671/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 22,[12, 197, 188],⟨areaIndex (0,1,3),true,(61297/200000)⟩⟩, .regular ⟨.polynomial 23,[198, 193, 20],⟨areaIndex (0,3,9),true,(158177/500000)⟩⟩,
   .regular ⟨.polynomial 24,[197, 13, 170],⟨areaIndex (0,4,5),true,(181671/500000)⟩⟩, .regular ⟨.polynomial 36,[19, 21, 177],⟨areaIndex (1,2,8),true,(161317/500000)⟩⟩,
   .regular ⟨.polynomial 0,[192, 190, 17],⟨areaIndex (1,3,4),true,(325073/1000000)⟩⟩, .regular ⟨.polynomial 25,[182, 179, 25],⟨areaIndex (2,5,8),true,(323441/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[183, 20, 171],⟨areaIndex (2,5,9),true,(1867/6250)⟩⟩, .regular ⟨.polynomial 27,[209, 184, 31, 13, 144],⟨areaIndex (0,2,7),true,(16731/125000)⟩⟩,
   .regular ⟨.polynomial 3,[191, 1, 188, 8, 120],⟨areaIndex (2,4,9),true,(7827/50000)⟩⟩, .regular ⟨.polynomial 28,[33, 177, 6, 3, 146],⟨areaIndex (0,5,8),true,(89771/500000)⟩⟩,
   .regular ⟨.polynomial 29,[10, 22, 7, 26, 34, 196, 170],⟨areaIndex (1,5,7),true,(192857/1000000)⟩⟩, .regular ⟨.polynomial 37,[181, 27, 2, 199, 191, 197, 34],⟨areaIndex (1,7,9),true,(7267/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(7267/62500)⟩, ⟨areaIndex (1,5,7),true,(192857/1000000)⟩, ⟨areaIndex (0,5,8),true,(89771/500000)⟩,
   ⟨areaIndex (2,4,9),true,(7827/50000)⟩, ⟨areaIndex (0,2,7),true,(16731/125000)⟩, ⟨areaIndex (2,5,9),true,(1867/6250)⟩,
   ⟨areaIndex (2,5,8),true,(323441/1000000)⟩, ⟨areaIndex (1,3,4),true,(325073/1000000)⟩, ⟨areaIndex (1,2,8),true,(161317/500000)⟩,
   ⟨areaIndex (0,4,5),true,(181671/500000)⟩, ⟨areaIndex (0,3,9),true,(158177/500000)⟩, ⟨areaIndex (0,1,3),true,(61297/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 10,[210, 189, 25, 36, 209, 12, 124],⟨areaIndex (0,4,7),true,(200937/1000000)⟩⟩, .regular ⟨.polynomial 30,[200, 210, 10, 201, 218, 26, 18],⟨areaIndex (0,1,4),true,(101733/500000)⟩⟩,
   .regular ⟨.polynomial 31,[197, 179, 184, 191, 194, 36, 40],⟨areaIndex (3,5,7),true,(188913/1000000)⟩⟩, .regular ⟨.polynomial 32,[185, 9, 6, 184, 195, 183, 38],⟨areaIndex (5,8,9),true,(179833/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[199, 181, 189, 30, 16, 35, 128],⟨areaIndex (4,7,9),true,(191319/1000000)⟩⟩, .regular ⟨.polynomial 34,[9, 214, 24],⟨areaIndex (0,2,3),true,(170213/500000)⟩⟩,
   .regular ⟨.polynomial 11,[213, 8, 186],⟨areaIndex (0,4,5),true,(182771/500000)⟩⟩, .regular ⟨.polynomial 16,[19],⟨areaIndex (2,4,9),false,(296311/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[13],⟨areaIndex (4,5,9),false,(4383/6250)⟩⟩, .regular ⟨.polynomial 18,[2],⟨areaIndex (0,2,5),true,(182771/500000)⟩⟩,
   .regular ⟨.polynomial 20,[22],⟨areaIndex (2,3,4),false,(296311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[184, 30, 220, 15, 4, 23, 196],⟨areaIndex (4,5,7),true,(351021/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(351021/1000000)⟩, ⟨areaIndex (2,3,4),false,(296311/1000000)⟩, ⟨areaIndex (0,2,5),true,(182771/500000)⟩,
   ⟨areaIndex (4,5,9),false,(4383/6250)⟩, ⟨areaIndex (2,4,9),false,(296311/1000000)⟩, ⟨areaIndex (0,4,5),true,(182771/500000)⟩,
   ⟨areaIndex (0,2,3),true,(170213/500000)⟩, ⟨areaIndex (4,7,9),true,(191319/1000000)⟩, ⟨areaIndex (5,8,9),true,(179833/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(188913/1000000)⟩, ⟨areaIndex (0,1,4),true,(101733/500000)⟩, ⟨areaIndex (0,4,7),true,(200937/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[185, 31, 221, 16, 14, 18, 193],⟨areaIndex (5,7,8),true,(138643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[185, 31, 12, 17, 23, 205, 195],⟨areaIndex (3,7,9),true,(130611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[179, 194, 16, 221, 38, 212, 15],⟨areaIndex (1,7,8),true,(109117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[180, 195, 17, 222, 9, 210, 209],⟨areaIndex (2,3,8),true,(222473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[29, 30, 220, 43, 235, 24, 218],⟨areaIndex (1,2,7),true,(121187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[177, 35, 215, 0, 33, 32, 224],⟨areaIndex (0,7,8),true,(28601/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[174, 15, 19, 218, 220, 210, 23],⟨areaIndex (2,7,9),true,(3523/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[171, 196, 19, 20, 26, 204, 201],⟨areaIndex (3,4,7),true,(6959/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[144, 17, 209, 39, 239, 31, 237],⟨areaIndex (0,1,7),true,(15067/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[170, 9, 210, 39, 235, 11],⟨areaIndex (0,2,7),true,(134709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[171, 202, 28, 72, 12, 15],⟨areaIndex (0,5,8),true,(180953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[62, 10, 209, 212, 217, 7],⟨areaIndex (2,3,7),true,(113617/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(113617/1000000)⟩, ⟨areaIndex (0,5,8),true,(180953/1000000)⟩, ⟨areaIndex (0,2,7),true,(134709/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(15067/125000)⟩, ⟨areaIndex (3,4,7),true,(6959/50000)⟩, ⟨areaIndex (2,7,9),true,(3523/31250)⟩,
   ⟨areaIndex (0,7,8),true,(28601/200000)⟩, ⟨areaIndex (1,2,7),true,(121187/1000000)⟩, ⟨areaIndex (2,3,8),true,(222473/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(109117/1000000)⟩, ⟨areaIndex (3,7,9),true,(130611/1000000)⟩, ⟨areaIndex (5,7,8),true,(138643/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[169, 204, 205, 207, 35, 22, 241],⟨areaIndex (0,1,8),true,(30199/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[170, 205, 206, 208, 19, 239, 15],⟨areaIndex (0,2,8),true,(80489/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[171, 206, 207, 209, 12, 21, 203],⟨areaIndex (7,8,9),true,(23467/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[18, 23, 163, 207, 191, 189],⟨areaIndex (0,8,9),false,(757601/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 237, 228],⟨areaIndex (0,1,3),true,(38317/125000)⟩⟩, .regular ⟨.polynomial 38,[7, 238, 5],⟨areaIndex (0,2,3),true,(170663/500000)⟩⟩,
   .regular ⟨.polynomial 23,[239, 234, 16],⟨areaIndex (0,3,9),true,(316611/1000000)⟩⟩, .regular ⟨.polynomial 24,[238, 8, 211],⟨areaIndex (0,4,5),true,(366953/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 17, 218],⟨areaIndex (1,2,8),true,(40413/125000)⟩⟩, .regular ⟨.polynomial 0,[233, 231, 13],⟨areaIndex (1,3,4),true,(16259/50000)⟩⟩,
   .regular ⟨.polynomial 25,[223, 220, 21],⟨areaIndex (2,5,8),true,(324643/1000000)⟩⟩, .regular ⟨.polynomial 26,[224, 16, 212],⟨areaIndex (2,5,9),true,(18671/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(18671/62500)⟩, ⟨areaIndex (2,5,8),true,(324643/1000000)⟩, ⟨areaIndex (1,3,4),true,(16259/50000)⟩,
   ⟨areaIndex (1,2,8),true,(40413/125000)⟩, ⟨areaIndex (0,4,5),true,(366953/1000000)⟩, ⟨areaIndex (0,3,9),true,(316611/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(170663/500000)⟩, ⟨areaIndex (0,1,3),true,(38317/125000)⟩, ⟨areaIndex (0,8,9),false,(757601/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(23467/200000)⟩, ⟨areaIndex (0,2,8),true,(80489/200000)⟩, ⟨areaIndex (0,1,8),true,(30199/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 3,[231, 0, 228, 48, 160],⟨areaIndex (2,4,9),true,(156543/1000000)⟩⟩, .regular ⟨.polynomial 39,[231, 219, 229, 222, 26],⟨areaIndex (3,5,9),true,(238383/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[28, 218, 6, 3, 187],⟨areaIndex (0,5,8),true,(9101/50000)⟩⟩, .regular ⟨.polynomial 29,[51, 18, 7, 22, 29, 237, 211],⟨areaIndex (1,5,7),true,(97049/500000)⟩⟩,
   .regular ⟨.polynomial 37,[222, 23, 3, 240, 232, 238, 29],⟨areaIndex (1,7,9),true,(116357/1000000)⟩⟩, .regular ⟨.polynomial 10,[251, 230, 21, 31, 250, 53, 165],⟨areaIndex (0,4,7),true,(201977/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[241, 251, 10, 242, 259, 22, 59],⟨areaIndex (0,1,4),true,(204197/1000000)⟩⟩, .regular ⟨.polynomial 31,[238, 220, 225, 232, 235, 31, 35],⟨areaIndex (3,5,7),true,(37837/200000)⟩⟩,
   .regular ⟨.polynomial 32,[226, 9, 7, 225, 236, 224, 33],⟨areaIndex (5,8,9),true,(180213/1000000)⟩⟩, .regular ⟨.polynomial 33,[240, 222, 230, 26, 57, 31, 169],⟨areaIndex (4,7,9),true,(23947/125000)⟩⟩,
   .regular ⟨.polynomial 11,[253, 7, 226],⟨areaIndex (0,4,5),true,(18401/50000)⟩⟩, .regular ⟨.polynomial 35,[11],⟨areaIndex (4,5,9),false,(43829/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(43829/62500)⟩, ⟨areaIndex (0,4,5),true,(18401/50000)⟩, ⟨areaIndex (4,7,9),true,(23947/125000)⟩,
   ⟨areaIndex (5,8,9),true,(180213/1000000)⟩, ⟨areaIndex (3,5,7),true,(37837/200000)⟩, ⟨areaIndex (0,1,4),true,(204197/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(201977/1000000)⟩, ⟨areaIndex (1,7,9),true,(116357/1000000)⟩, ⟨areaIndex (1,5,7),true,(97049/500000)⟩,
   ⟨areaIndex (0,5,8),true,(9101/50000)⟩, ⟨areaIndex (3,5,9),true,(238383/1000000)⟩, ⟨areaIndex (2,4,9),true,(156543/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 18,[1],⟨areaIndex (0,2,5),true,(18401/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[222, 25, 258, 27, 2, 61, 234],⟨areaIndex (4,5,7),true,(351437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[223, 26, 259, 28, 11, 15, 231],⟨areaIndex (5,7,8),true,(139223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[223, 69, 9, 29, 20, 243, 233],⟨areaIndex (3,7,9),true,(65327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[217, 232, 13, 259, 31, 250, 12],⟨areaIndex (1,7,8),true,(109281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[218, 233, 14, 260, 23, 248, 247],⟨areaIndex (2,3,8),true,(222587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[26, 27, 258, 36, 273, 21, 256],⟨areaIndex (1,2,7),true,(121271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[215, 73, 253, 0, 30, 29, 262],⟨areaIndex (0,7,8),true,(143347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[212, 12, 16, 256, 258, 248, 20],⟨areaIndex (2,7,9),true,(112737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[209, 234, 16, 17, 23, 242, 239],⟨areaIndex (3,4,7),true,(139207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[182, 14, 247, 34, 277, 29, 275],⟨areaIndex (0,1,7),true,(120543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[208, 9, 248, 77, 273, 10],⟨areaIndex (0,2,7),true,(67563/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(67563/500000)⟩, ⟨areaIndex (0,1,7),true,(120543/1000000)⟩, ⟨areaIndex (3,4,7),true,(139207/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(112737/1000000)⟩, ⟨areaIndex (0,7,8),true,(143347/1000000)⟩, ⟨areaIndex (1,2,7),true,(121271/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(222587/1000000)⟩, ⟨areaIndex (1,7,8),true,(109281/1000000)⟩, ⟨areaIndex (3,7,9),true,(65327/500000)⟩,
   ⟨areaIndex (5,7,8),true,(139223/1000000)⟩, ⟨areaIndex (4,5,7),true,(351437/1000000)⟩, ⟨areaIndex (0,2,5),true,(18401/50000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[209, 240, 25, 110, 11, 13],⟨areaIndex (0,5,8),true,(36541/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[100, 10, 247, 250, 255, 7],⟨areaIndex (2,3,7),true,(28409/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[207, 242, 243, 245, 33, 19, 279],⟨areaIndex (0,1,8),true,(30227/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[208, 243, 244, 246, 33, 277, 14],⟨areaIndex (0,2,8),true,(201733/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[209, 244, 245, 247, 12, 18, 241],⟨areaIndex (7,8,9),true,(29347/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[17, 20, 201, 245, 229, 227],⟨areaIndex (0,8,9),false,(378799/500000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 275, 266],⟨areaIndex (0,1,3),true,(306543/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 276, 5],⟨areaIndex (0,2,3),true,(170881/500000)⟩⟩,
   .regular ⟨.polynomial 23,[277, 272, 16],⟨areaIndex (0,3,9),true,(158327/500000)⟩⟩, .regular ⟨.polynomial 24,[276, 8, 249],⟨areaIndex (0,4,5),true,(73741/200000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 17, 256],⟨areaIndex (1,2,8),true,(10111/31250)⟩⟩, .regular ⟨.polynomial 0,[271, 269, 13],⟨areaIndex (1,3,4),true,(325207/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(325207/1000000)⟩, ⟨areaIndex (1,2,8),true,(10111/31250)⟩, ⟨areaIndex (0,4,5),true,(73741/200000)⟩,
   ⟨areaIndex (0,3,9),true,(158327/500000)⟩, ⟨areaIndex (0,2,3),true,(170881/500000)⟩, ⟨areaIndex (0,1,3),true,(306543/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(378799/500000)⟩, ⟨areaIndex (7,8,9),true,(29347/250000)⟩, ⟨areaIndex (0,2,8),true,(201733/500000)⟩,
   ⟨areaIndex (0,1,8),true,(30227/200000)⟩, ⟨areaIndex (2,3,7),true,(28409/250000)⟩, ⟨areaIndex (0,5,8),true,(36541/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 25,[261, 258, 21],⟨areaIndex (2,5,8),true,(325223/1000000)⟩⟩, .regular ⟨.polynomial 26,[262, 16, 250],⟨areaIndex (2,5,9),true,(298737/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[25, 254, 4, 1, 223],⟨areaIndex (0,5,8),true,(22903/125000)⟩⟩, .regular ⟨.polynomial 29,[87, 16, 5, 20, 26, 273, 247],⟨areaIndex (1,5,7),true,(194667/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[258, 21, 39, 276, 268, 274, 65],⟨areaIndex (1,7,9),true,(116383/1000000)⟩⟩, .regular ⟨.polynomial 10,[287, 266, 19, 28, 286, 89, 201],⟨areaIndex (0,4,7),true,(202469/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[277, 287, 8, 278, 295, 20, 95],⟨areaIndex (0,1,4),true,(204547/1000000)⟩⟩, .regular ⟨.polynomial 40,[12, 259, 280, 286, 296, 262, 246],⟨areaIndex (1,4,8),true,(106891/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[275, 257, 262, 269, 272, 30, 72],⟨areaIndex (3,5,7),true,(47329/250000)⟩⟩, .regular ⟨.polynomial 33,[276, 258, 266, 24, 93, 29, 205],⟨areaIndex (4,7,9),true,(191619/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[289, 7, 262],⟨areaIndex (0,4,5),true,(46153/125000)⟩⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (0,2,5),true,(46153/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(46153/125000)⟩, ⟨areaIndex (0,4,5),true,(46153/125000)⟩, ⟨areaIndex (4,7,9),true,(191619/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(47329/250000)⟩, ⟨areaIndex (1,4,8),true,(106891/1000000)⟩, ⟨areaIndex (0,1,4),true,(204547/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(202469/1000000)⟩, ⟨areaIndex (1,7,9),true,(116383/1000000)⟩, ⟨areaIndex (1,5,7),true,(194667/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(22903/125000)⟩, ⟨areaIndex (2,5,9),true,(298737/1000000)⟩, ⟨areaIndex (2,5,8),true,(325223/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[257, 22, 293, 24, 1, 96, 269],⟨areaIndex (4,5,7),true,(351639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[258, 23, 294, 25, 10, 12, 266],⟨areaIndex (5,7,8),true,(8719/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[258, 104, 8, 26, 17, 278, 268],⟨areaIndex (3,7,9),true,(130661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[252, 267, 12, 294, 28, 285, 11],⟨areaIndex (1,7,8),true,(54677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[253, 268, 13, 295, 20, 283, 282],⟨areaIndex (2,3,8),true,(111321/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[23, 24, 293, 33, 308, 18, 291],⟨areaIndex (1,2,7),true,(121301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[250, 108, 288, 0, 27, 26, 297],⟨areaIndex (0,7,8),true,(143503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[247, 10, 15, 291, 293, 283, 17],⟨areaIndex (2,7,9),true,(56369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[244, 269, 15, 16, 20, 277, 274],⟨areaIndex (3,4,7),true,(27843/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[217, 12, 282, 31, 312, 26, 310],⟨areaIndex (0,1,7),true,(3767/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[243, 9, 283, 112, 308, 10],⟨areaIndex (0,2,7),true,(135329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[244, 275, 22, 145, 11, 12],⟨areaIndex (0,5,8),true,(91779/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(91779/500000)⟩, ⟨areaIndex (0,2,7),true,(135329/1000000)⟩, ⟨areaIndex (0,1,7),true,(3767/31250)⟩,
   ⟨areaIndex (3,4,7),true,(27843/200000)⟩, ⟨areaIndex (2,7,9),true,(56369/500000)⟩, ⟨areaIndex (0,7,8),true,(143503/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(121301/1000000)⟩, ⟨areaIndex (2,3,8),true,(111321/500000)⟩, ⟨areaIndex (1,7,8),true,(54677/500000)⟩,
   ⟨areaIndex (3,7,9),true,(130661/1000000)⟩, ⟨areaIndex (5,7,8),true,(8719/62500)⟩, ⟨areaIndex (4,5,7),true,(351639/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[135, 10, 282, 285, 290, 7],⟨areaIndex (2,3,7),true,(28411/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[242, 277, 278, 280, 30, 18, 314],⟨areaIndex (0,1,8),true,(151199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[243, 278, 279, 281, 30, 312, 14],⟨areaIndex (0,2,8),true,(403961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[244, 279, 280, 282, 12, 17, 276],⟨areaIndex (7,8,9),true,(117397/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 309, 300],⟨areaIndex (0,1,3),true,(19159/62500)⟩⟩, .regular ⟨.polynomial 38,[6, 310, 4],⟨areaIndex (0,2,3),true,(341973/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[311, 306, 15],⟨areaIndex (0,3,9),true,(316661/1000000)⟩⟩, .regular ⟨.polynomial 24,[310, 7, 283],⟨areaIndex (0,4,5),true,(184779/500000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 16, 290],⟨areaIndex (1,2,8),true,(64731/200000)⟩⟩, .regular ⟨.polynomial 0,[305, 303, 12],⟨areaIndex (1,3,4),true,(65043/200000)⟩⟩,
   .regular ⟨.polynomial 25,[295, 292, 20],⟨areaIndex (2,5,8),true,(5086/15625)⟩⟩, .regular ⟨.polynomial 26,[296, 15, 284],⟨areaIndex (2,5,9),true,(149369/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(149369/500000)⟩, ⟨areaIndex (2,5,8),true,(5086/15625)⟩, ⟨areaIndex (1,3,4),true,(65043/200000)⟩,
   ⟨areaIndex (1,2,8),true,(64731/200000)⟩, ⟨areaIndex (0,4,5),true,(184779/500000)⟩, ⟨areaIndex (0,3,9),true,(316661/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(341973/1000000)⟩, ⟨areaIndex (0,1,3),true,(19159/62500)⟩, ⟨areaIndex (7,8,9),true,(117397/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(403961/1000000)⟩, ⟨areaIndex (0,1,8),true,(151199/1000000)⟩, ⟨areaIndex (2,3,7),true,(28411/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 3,[303, 0, 300, 120, 232],⟨areaIndex (2,4,9),true,(2446/15625)⟩⟩, .regular ⟨.polynomial 28,[25, 289, 5, 2, 258],⟨areaIndex (0,5,8),true,(18381/100000)⟩⟩,
   .regular ⟨.polynomial 29,[122, 16, 6, 20, 26, 308, 282],⟨areaIndex (1,5,7),true,(194937/1000000)⟩⟩, .regular ⟨.polynomial 37,[293, 21, 2, 311, 303, 309, 100],⟨areaIndex (1,7,9),true,(116393/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[322, 301, 19, 28, 321, 124, 236],⟨areaIndex (0,4,7),true,(101353/500000)⟩⟩, .regular ⟨.polynomial 30,[312, 322, 9, 313, 330, 20, 130],⟨areaIndex (0,1,4),true,(51179/250000)⟩⟩,
   .regular ⟨.polynomial 33,[309, 291, 299, 22, 126, 27, 238],⟨areaIndex (4,7,9),true,(95813/500000)⟩⟩, .regular ⟨.polynomial 11,[322, 5, 295],⟨areaIndex (0,4,5),true,(36981/100000)⟩⟩,
   .regular ⟨.polynomial 35,[8],⟨areaIndex (4,5,9),false,(350631/500000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (0,2,5),true,(36981/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[291, 21, 327, 23, 2, 130, 303],⟨areaIndex (4,5,7),true,(351737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[292, 22, 328, 24, 9, 12, 300],⟨areaIndex (5,7,8),true,(3491/25000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(3491/25000)⟩, ⟨areaIndex (4,5,7),true,(351737/1000000)⟩, ⟨areaIndex (0,2,5),true,(36981/100000)⟩,
   ⟨areaIndex (4,5,9),false,(350631/500000)⟩, ⟨areaIndex (0,4,5),true,(36981/100000)⟩, ⟨areaIndex (4,7,9),true,(95813/500000)⟩,
   ⟨areaIndex (0,1,4),true,(51179/250000)⟩, ⟨areaIndex (0,4,7),true,(101353/500000)⟩, ⟨areaIndex (1,7,9),true,(116393/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(194937/1000000)⟩, ⟨areaIndex (0,5,8),true,(18381/100000)⟩, ⟨areaIndex (2,4,9),true,(2446/15625)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[292, 138, 7, 25, 17, 312, 302],⟨areaIndex (3,7,9),true,(65331/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[286, 301, 11, 328, 27, 319, 10],⟨areaIndex (1,7,8),true,(27347/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[287, 302, 12, 329, 20, 317, 316],⟨areaIndex (2,3,8),true,(55667/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[57, 23, 327, 32, 342, 18, 325],⟨areaIndex (1,2,7),true,(60657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[284, 142, 322, 0, 26, 25, 331],⟨areaIndex (0,7,8),true,(71789/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[277, 302, 13, 14, 19, 310, 307],⟨areaIndex (3,4,7),true,(69609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[275, 7, 315, 144, 340, 8],⟨areaIndex (0,2,7),true,(33857/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[276, 307, 20, 177, 9, 11],⟨areaIndex (0,5,8),true,(183973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,5,9, true⟩,[277, 308, 21, 178, 20, 11],⟨areaIndex (5,8,9),false,(446649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[168, 9, 315, 318, 323, 6],⟨areaIndex (2,3,7),true,(113649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[275, 310, 311, 313, 29, 16, 347],⟨areaIndex (0,1,8),true,(15123/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[276, 311, 312, 314, 29, 345, 13],⟨areaIndex (0,2,8),true,(202101/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(202101/500000)⟩, ⟨areaIndex (0,1,8),true,(15123/100000)⟩, ⟨areaIndex (2,3,7),true,(113649/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(446649/1000000)⟩, ⟨areaIndex (0,5,8),true,(183973/1000000)⟩, ⟨areaIndex (0,2,7),true,(33857/250000)⟩,
   ⟨areaIndex (3,4,7),true,(69609/500000)⟩, ⟨areaIndex (0,7,8),true,(71789/500000)⟩, ⟨areaIndex (1,2,7),true,(60657/500000)⟩,
   ⟨areaIndex (2,3,8),true,(55667/250000)⟩, ⟨areaIndex (1,7,8),true,(27347/250000)⟩, ⟨areaIndex (3,7,9),true,(65331/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[277, 312, 313, 315, 11, 17, 309],⟨areaIndex (7,8,9),true,(117399/1000000)⟩⟩, .regular ⟨.polynomial 38,[6, 342, 3],⟨areaIndex (0,2,3),true,(342077/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[343, 338, 13],⟨areaIndex (0,3,9),true,(158331/500000)⟩⟩, .regular ⟨.polynomial 24,[342, 7, 315],⟨areaIndex (0,4,5),true,(369973/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 14, 322],⟨areaIndex (1,2,8),true,(161851/500000)⟩⟩, .regular ⟨.polynomial 0,[337, 335, 11],⟨areaIndex (1,3,4),true,(162609/500000)⟩⟩,
   .regular ⟨.polynomial 25,[327, 324, 18],⟨areaIndex (2,5,8),true,(8141/25000)⟩⟩, .regular ⟨.polynomial 28,[21, 319, 3, 0, 288],⟨areaIndex (0,5,8),true,(36819/200000)⟩⟩,
   .regular ⟨.polynomial 29,[152, 46, 4, 16, 22, 338, 312],⟨areaIndex (1,5,7),true,(48767/250000)⟩⟩, .regular ⟨.polynomial 37,[323, 17, 32, 341, 333, 339, 130],⟨areaIndex (1,7,9),true,(116397/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[352, 331, 16, 24, 351, 154, 266],⟨areaIndex (0,4,7),true,(202821/1000000)⟩⟩, .regular ⟨.polynomial 30,[342, 352, 7, 343, 360, 17, 160],⟨areaIndex (0,1,4),true,(102399/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(102399/500000)⟩, ⟨areaIndex (0,4,7),true,(202821/1000000)⟩, ⟨areaIndex (1,7,9),true,(116397/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(48767/250000)⟩, ⟨areaIndex (0,5,8),true,(36819/200000)⟩, ⟨areaIndex (2,5,8),true,(8141/25000)⟩,
   ⟨areaIndex (1,3,4),true,(162609/500000)⟩, ⟨areaIndex (1,2,8),true,(161851/500000)⟩, ⟨areaIndex (0,4,5),true,(369973/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(158331/500000)⟩, ⟨areaIndex (0,2,3),true,(342077/1000000)⟩, ⟨areaIndex (7,8,9),true,(117399/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 11,[351, 4, 324],⟨areaIndex (0,4,5),true,(74019/200000)⟩⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (0,2,5),true,(74019/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[319, 16, 355, 19, 1, 158, 331],⟨areaIndex (4,5,7),true,(70357/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[320, 17, 356, 20, 7, 8, 328],⟨areaIndex (5,7,8),true,(139707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[320, 166, 5, 21, 13, 340, 330],⟨areaIndex (3,7,9),true,(130663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[315, 0, 353, 358, 315],⟨areaIndex (0,7,9),false,(45267/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[315, 330, 10, 357, 56, 348, 9],⟨areaIndex (1,7,8),true,(27351/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[316, 331, 11, 358, 17, 346, 345],⟨areaIndex (2,3,8),true,(111341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[86, 19, 356, 27, 371, 15, 354],⟨areaIndex (1,2,7),true,(3033/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[313, 171, 351, 0, 22, 21, 360],⟨areaIndex (0,7,8),true,(28723/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[306, 331, 12, 13, 16, 339, 336],⟨areaIndex (3,4,7),true,(139219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[304, 8, 344, 173, 369, 9],⟨areaIndex (0,2,7),true,(33869/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(33869/250000)⟩, ⟨areaIndex (3,4,7),true,(139219/1000000)⟩, ⟨areaIndex (0,7,8),true,(28723/200000)⟩,
   ⟨areaIndex (1,2,7),true,(3033/25000)⟩, ⟨areaIndex (2,3,8),true,(111341/500000)⟩, ⟨areaIndex (1,7,8),true,(27351/250000)⟩,
   ⟨areaIndex (0,7,9),false,(45267/125000)⟩, ⟨areaIndex (3,7,9),true,(130663/1000000)⟩, ⟨areaIndex (5,7,8),true,(139707/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(70357/200000)⟩, ⟨areaIndex (0,2,5),true,(74019/200000)⟩, ⟨areaIndex (0,4,5),true,(74019/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[305, 336, 17, 206, 10, 11],⟨areaIndex (0,5,8),true,(92087/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[196, 9, 343, 346, 351, 5],⟨areaIndex (2,3,7),true,(113651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[303, 338, 339, 341, 57, 14, 375],⟨areaIndex (0,1,8),true,(37811/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[304, 339, 340, 342, 25, 373, 13],⟨areaIndex (0,2,8),true,(404319/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 369, 2],⟨areaIndex (0,2,3),true,(342127/1000000)⟩⟩, .regular ⟨.polynomial 24,[368, 4, 341],⟨areaIndex (0,4,5),true,(185087/500000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 11, 348],⟨areaIndex (1,2,8),true,(80931/250000)⟩⟩, .regular ⟨.polynomial 25,[352, 349, 15],⟨areaIndex (2,5,8),true,(325707/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 344, 2, 0, 313],⟨areaIndex (0,5,8),true,(92117/500000)⟩⟩, .regular ⟨.polynomial 29,[177, 71, 3, 12, 19, 363, 337],⟨areaIndex (1,5,7),true,(195131/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[348, 13, 57, 366, 358, 364, 155],⟨areaIndex (1,7,9),true,(116399/1000000)⟩⟩, .regular ⟨.polynomial 30,[366, 376, 5, 367, 384, 12, 184],⟨areaIndex (0,1,4),true,(102419/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(102419/500000)⟩, ⟨areaIndex (1,7,9),true,(116399/1000000)⟩, ⟨areaIndex (1,5,7),true,(195131/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(92117/500000)⟩, ⟨areaIndex (2,5,8),true,(325707/1000000)⟩, ⟨areaIndex (1,2,8),true,(80931/250000)⟩,
   ⟨areaIndex (0,4,5),true,(185087/500000)⟩, ⟨areaIndex (0,2,3),true,(342127/1000000)⟩, ⟨areaIndex (0,2,8),true,(404319/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(37811/250000)⟩, ⟨areaIndex (2,3,7),true,(113651/1000000)⟩, ⟨areaIndex (0,5,8),true,(92087/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 33,[363, 345, 353, 76, 180, 19, 292],⟨areaIndex (4,7,9),true,(47907/250000)⟩⟩, .regular ⟨.polynomial 11,[376, 4, 349],⟨areaIndex (0,4,5),true,(185117/500000)⟩⟩,
   .regular ⟨.polynomial 41,[368, 3, 1],⟨areaIndex (1,4,9),true,(401027/1000000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (0,2,5),true,(185117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,1,9, true⟩,[345, 14, 381, 16, 346, 374, 327],⟨areaIndex (1,7,9),false,(440039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[346, 15, 382, 17, 3, 185, 358],⟨areaIndex (4,5,7),true,(5497/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[347, 16, 383, 18, 9, 10, 355],⟨areaIndex (5,7,8),true,(139739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[340, 355, 10, 382, 81, 373, 9],⟨areaIndex (1,7,8),true,(27353/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[341, 356, 11, 383, 15, 371, 370],⟨areaIndex (2,3,8),true,(6959/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[111, 44, 381, 23, 396, 14, 379],⟨areaIndex (1,2,7),true,(60661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[338, 196, 376, 0, 19, 18, 385],⟨areaIndex (0,7,8),true,(8977/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[328, 5, 368, 197, 393, 7],⟨areaIndex (0,2,7),true,(135499/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(135499/1000000)⟩, ⟨areaIndex (0,7,8),true,(8977/62500)⟩, ⟨areaIndex (1,2,7),true,(60661/500000)⟩,
   ⟨areaIndex (2,3,8),true,(6959/31250)⟩, ⟨areaIndex (1,7,8),true,(27353/250000)⟩, ⟨areaIndex (5,7,8),true,(139739/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(5497/15625)⟩, ⟨areaIndex (1,7,9),false,(440039/1000000)⟩, ⟨areaIndex (0,2,5),true,(185117/500000)⟩,
   ⟨areaIndex (1,4,9),true,(401027/1000000)⟩, ⟨areaIndex (0,4,5),true,(185117/500000)⟩, ⟨areaIndex (4,7,9),true,(47907/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[329, 360, 16, 230, 8, 10],⟨areaIndex (0,5,8),true,(184273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[220, 6, 367, 370, 375, 4],⟨areaIndex (2,3,7),true,(28413/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[327, 362, 363, 365, 81, 14, 399],⟨areaIndex (0,1,8),true,(151251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[328, 363, 364, 366, 22, 397, 11],⟨areaIndex (0,2,8),true,(50547/125000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 393, 2],⟨areaIndex (0,2,3),true,(342151/1000000)⟩⟩, .regular ⟨.polynomial 24,[392, 4, 365],⟨areaIndex (0,4,5),true,(370273/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 384, 204],⟨areaIndex (1,2,4),true,(177991/500000)⟩⟩, .regular ⟨.polynomial 36,[9, 11, 373],⟨areaIndex (1,2,8),true,(161867/500000)⟩⟩,
   .regular ⟨.polynomial 25,[377, 374, 13],⟨areaIndex (2,5,8),true,(325739/1000000)⟩⟩, .regular ⟨.polynomial 43,[408, 201, 17, 2, 361],⟨areaIndex (1,2,5),true,(11723/50000)⟩⟩,
   .regular ⟨.polynomial 44,[3, 382, 392, 385, 182],⟨areaIndex (1,2,3),true,(80777/500000)⟩⟩, .regular ⟨.polynomial 45,[19, 376, 5, 385, 340],⟨areaIndex (0,3,5),true,(334289/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(334289/1000000)⟩, ⟨areaIndex (1,2,3),true,(80777/500000)⟩, ⟨areaIndex (1,2,5),true,(11723/50000)⟩,
   ⟨areaIndex (2,5,8),true,(325739/1000000)⟩, ⟨areaIndex (1,2,8),true,(161867/500000)⟩, ⟨areaIndex (1,2,4),true,(177991/500000)⟩,
   ⟨areaIndex (0,4,5),true,(370273/1000000)⟩, ⟨areaIndex (0,2,3),true,(342151/1000000)⟩, ⟨areaIndex (0,2,8),true,(50547/125000)⟩,
   ⟨areaIndex (0,1,8),true,(151251/1000000)⟩, ⟨areaIndex (2,3,7),true,(28413/250000)⟩, ⟨areaIndex (0,5,8),true,(184273/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 28,[20, 372, 6, 3, 341],⟨areaIndex (0,5,8),true,(92151/500000)⟩⟩, .regular ⟨.polynomial 46,[395, 375, 22, 385, 185],⟨areaIndex (1,3,9),true,(31011/200000)⟩⟩,
   .regular ⟨.polynomial 29,[206, 100, 8, 16, 22, 392, 366],⟨areaIndex (1,5,7),true,(195161/1000000)⟩⟩, .regular ⟨.polynomial 10,[405, 384, 40, 23, 404, 207, 319],⟨areaIndex (0,4,7),true,(202903/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[395, 405, 10, 396, 413, 41, 213],⟨areaIndex (0,1,4),true,(102429/500000)⟩⟩, .regular ⟨.polynomial 31,[392, 374, 379, 386, 389, 23, 189],⟨areaIndex (3,5,7),true,(23679/125000)⟩⟩,
   .regular ⟨.polynomial 11,[405, 5, 378],⟨areaIndex (0,4,5),true,(185151/500000)⟩⟩, .regular ⟨.polynomial 47,[4, 32, 376],⟨areaIndex (1,5,9),true,(5057/12500)⟩⟩,
   .regular ⟨.polynomial 18,[1],⟨areaIndex (0,2,5),true,(185151/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[374, 19, 410, 21, 2, 213, 386],⟨areaIndex (4,5,7),true,(17591/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[375, 20, 411, 22, 9, 13, 383],⟨areaIndex (5,7,8),true,(27951/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[137, 70, 407, 24, 422, 15, 405],⟨areaIndex (1,2,7),true,(30331/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(30331/250000)⟩, ⟨areaIndex (5,7,8),true,(27951/200000)⟩, ⟨areaIndex (4,5,7),true,(17591/50000)⟩,
   ⟨areaIndex (0,2,5),true,(185151/500000)⟩, ⟨areaIndex (1,5,9),true,(5057/12500)⟩, ⟨areaIndex (0,4,5),true,(185151/500000)⟩,
   ⟨areaIndex (3,5,7),true,(23679/125000)⟩, ⟨areaIndex (0,1,4),true,(102429/500000)⟩, ⟨areaIndex (0,4,7),true,(202903/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(195161/1000000)⟩, ⟨areaIndex (1,3,9),true,(31011/200000)⟩, ⟨areaIndex (0,5,8),true,(92151/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[364, 222, 402, 0, 21, 20, 411],⟨areaIndex (0,7,8),true,(143641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[354, 3, 394, 223, 419, 4],⟨areaIndex (0,2,7),true,(13551/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, true⟩,[355, 4, 395, 224, 5, 7],⟨areaIndex (0,5,7),true,(195801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, true⟩,[356, 5, 396, 225, 196, 331],⟨areaIndex (2,3,7),false,(9313/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[353, 388, 389, 391, 107, 11, 425],⟨areaIndex (0,1,8),true,(30251/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[354, 389, 390, 392, 24, 423, 8],⟨areaIndex (0,2,8),true,(101101/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(101101/250000)⟩, ⟨areaIndex (0,1,8),true,(30251/200000)⟩, ⟨areaIndex (2,3,7),false,(9313/25000)⟩,
   ⟨areaIndex (0,5,7),true,(195801/1000000)⟩, ⟨areaIndex (0,2,7),true,(13551/100000)⟩, ⟨areaIndex (0,7,8),true,(143641/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(19159/62500)⟩, ⟨areaIndex (0,1,4),true,(102429/500000)⟩,
   ⟨areaIndex (0,1,4),false,(10524137243/15625000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(3767/31250)⟩,
   ⟨areaIndex (0,1,8),true,(30251/200000)⟩, ⟨areaIndex (0,2,3),true,(342151/1000000)⟩, ⟨areaIndex (0,2,4),true,(330867/500000)⟩,
   ⟨areaIndex (0,2,4),false,(26289/31250)⟩, ⟨areaIndex (0,2,5),true,(185151/500000)⟩, ⟨areaIndex (0,2,5),false,(2296160127/3125000000)⟩,
   ⟨areaIndex (0,2,7),true,(13551/100000)⟩, ⟨areaIndex (0,2,7),false,(28445660217/62500000000)⟩, ⟨areaIndex (0,2,8),true,(101101/250000)⟩,
   ⟨areaIndex (0,3,4),false,(67495281271/100000000000)⟩, ⟨areaIndex (0,3,5),true,(334289/1000000)⟩, ⟨areaIndex (0,3,5),false,(87343/100000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),false,(585799/1000000)⟩, ⟨areaIndex (0,4,5),true,(185151/500000)⟩,
   ⟨areaIndex (0,4,7),true,(202903/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),false,(87343/100000)⟩,
   ⟨areaIndex (0,5,7),true,(195801/1000000)⟩, ⟨areaIndex (0,5,7),false,(292979/500000)⟩, ⟨areaIndex (0,5,8),false,(10975434037/20000000000)⟩,
   ⟨areaIndex (0,5,9),false,(87343/100000)⟩, ⟨areaIndex (0,7,8),true,(143641/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),false,(45267/125000)⟩, ⟨areaIndex (1,2,3),true,(80777/500000)⟩, ⟨areaIndex (1,2,3),false,(20937237279/40000000000)⟩,
   ⟨areaIndex (1,2,4),true,(177991/500000)⟩, ⟨areaIndex (1,2,4),false,(29391/40000)⟩, ⟨areaIndex (1,2,5),true,(11723/50000)⟩,
   ⟨areaIndex (1,2,7),true,(30331/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),false,(131341081439/200000000000)⟩,
   ⟨areaIndex (1,3,5),true,(604352298487/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(969375064537/1000000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(31011/200000)⟩, ⟨areaIndex (1,3,9),false,(523427223073/1000000000000)⟩, ⟨areaIndex (1,4,5),true,(1064465951289/2000000000000)⟩,
   ⟨areaIndex (1,4,5),false,(26289/31250)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(106891/1000000)⟩,
   ⟨areaIndex (1,4,9),false,(82324761523/100000000000)⟩, ⟨areaIndex (1,5,7),true,(195161/1000000)⟩, ⟨areaIndex (1,5,7),false,(59691/100000)⟩,
   ⟨areaIndex (1,5,8),false,(154131/250000)⟩, ⟨areaIndex (1,5,9),true,(5057/12500)⟩, ⟨areaIndex (1,5,9),false,(935669332819/1000000000000)⟩,
   ⟨areaIndex (1,7,8),false,(197683/500000)⟩, ⟨areaIndex (1,7,9),true,(116399/1000000)⟩, ⟨areaIndex (1,7,9),false,(440039/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(30032716479/62500000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,7),true,(28413/250000)⟩,
   ⟨areaIndex (2,3,7),false,(9313/25000)⟩, ⟨areaIndex (2,3,8),false,(460514723707/1000000000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(703689/1000000)⟩, ⟨areaIndex (2,4,5),false,(26289/31250)⟩, ⟨areaIndex (2,4,7),true,(7083/50000)⟩,
   ⟨areaIndex (2,4,8),true,(172821/1000000)⟩, ⟨areaIndex (2,4,8),false,(403617/1000000)⟩, ⟨areaIndex (2,4,9),false,(296311/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(575427/1000000)⟩, ⟨areaIndex (2,5,9),true,(149369/500000)⟩,
   ⟨areaIndex (2,5,9),false,(300091151201/500000000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(56369/500000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,4,5),false,(32467283521/62500000000)⟩, ⟨areaIndex (3,4,8),false,(280448593431/1000000000000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(23679/125000)⟩, ⟨areaIndex (3,5,7),false,(94583/200000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(238383/1000000)⟩, ⟨areaIndex (3,7,9),true,(130663/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(17591/50000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(199908848799/500000000000)⟩,
   ⟨areaIndex (4,5,9),false,(350631/500000)⟩, ⟨areaIndex (4,7,8),true,(103839/1000000)⟩, ⟨areaIndex (4,7,9),true,(47907/250000)⟩,
   ⟨areaIndex (4,8,9),true,(11233/100000)⟩, ⟨areaIndex (5,7,8),true,(27951/200000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),false,(446649/1000000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmphhStage2
