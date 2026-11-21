module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppmmmmpp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppmmmmppEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-11319544071) 62500000000)),
    .box (0, 3, 6) true ((mkRat (-16510502291) 62500000000)),
    .box (0, 3, 9) true ((mkRat (-10000400093) 62500000000)),
    .box (0, 4, 6) false ((mkRat (-19366827999) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-114699989747) 250000000000)),
    .box (0, 5, 7) false ((mkRat (14856794031) 1000000000000)),
    .box (0, 5, 9) false ((mkRat (-662205713) 31250000000)),
    .box (0, 8, 9) false ((mkRat (-28690921303) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-161509923449) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (26312825637) 500000000000)),
    .box (1, 5, 6) true ((mkRat (18274846599) 250000000000)),
    .box (1, 5, 7) true ((mkRat (11151399057) 125000000000)),
    .box (1, 5, 8) true ((mkRat (34120518143) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (15275832433) 250000000000)),
    .box (1, 8, 9) false ((mkRat (-118751216793) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (-1868662267) 40000000000)),
    .box (2, 4, 9) false ((mkRat (-514024961) 62500000000)),
    .box (2, 5, 6) false ((mkRat (20078557841) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-481909343) 2500000000)),
    .box (2, 5, 8) false ((mkRat (-9082412457) 40000000000)),
    .box (2, 5, 9) false ((mkRat (-282130091) 1953125000)),
    .box (2, 6, 7) false ((mkRat (1625144273) 31250000000)),
    .box (2, 6, 9) false ((mkRat (1325823033) 50000000000)),
    .box (3, 4, 5) true ((mkRat (-313932328147) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-97903084851) 250000000000)),
    .box (3, 5, 9) false ((mkRat (-7006503657) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-8698232053) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (21037951401) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-91919825829) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-210809229067) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (6750998661) 125000000000)),
    .box (5, 8, 9) false ((mkRat (-9061984431) 200000000000)),
    .box (6, 8, 9) false ((mkRat (11447812281) 500000000000)),
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((0, 6, 7), false)⟩ 3 7 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .capacity ⟨(4, 5, 7), [6], 9, ((5, 7, 9), false)⟩ true ((mkRat (138452674087) 200000000000)),
    .plucker ⟨6, 0, 2, 5, 9⟩ ((0, 6, 9), false),
    .plucker ⟨7, 0, 1, 5, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 0, 5, 6, 9⟩ ((6, 7, 9), false)],
   .mesh (0, 4, 7, 6, 5, 9) true⟩

def bittt_node_rmmppmmmmppEndInput : Box := [((mkRat (222427) 500000), (mkRat (892759) 1000000)), ((mkRat (54641) 125000), (mkRat (892759) 1000000)), ((mkRat (104169) 1000000), (mkRat (13297) 62500)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (58247) 500000), (mkRat (209057) 1000000)), ((mkRat (22559) 100000), (mkRat (21787) 40000)), ((mkRat (176919) 500000), (mkRat (638297) 1000000)), ((mkRat (399967) 1000000), (mkRat (174931) 250000)), ((mkRat (749791) 1000000), 1), ((mkRat (53593) 100000), (mkRat (880153) 1000000)), ((mkRat (105507) 200000), (mkRat (880157) 1000000)), ((mkRat (181229) 200000), 1), ((mkRat (364909) 500000), (mkRat (864131) 1000000)), ((mkRat (85963) 250000), (mkRat (171543) 250000))]

def bittt_node_rmmppmmmmppEndFacts0 : List SFact := (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))

def bittt_node_rmmppmmmmppEndSignData1 : List SignStep := (bittt_node_rmmppmmmmppEnd.signs.drop 0).take 8
def bittt_node_rmmppmmmmppEndFacts1 : List SFact := bittt_node_rmmppmmmmppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmppEndFacts0
theorem bittt_node_rmmppmmmmppEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppmmmmppEndInput bittt_node_rmmppmmmmppEndFacts0 bittt_node_rmmppmmmmppEndSignData1 = some bittt_node_rmmppmmmmppEndFacts1 := by
  decide +kernel

def bittt_node_rmmppmmmmppEndSignData2 : List SignStep := (bittt_node_rmmppmmmmppEnd.signs.drop 8).take 8
def bittt_node_rmmppmmmmppEndFacts2 : List SFact := bittt_node_rmmppmmmmppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmppEndFacts1
theorem bittt_node_rmmppmmmmppEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppmmmmppEndInput bittt_node_rmmppmmmmppEndFacts1 bittt_node_rmmppmmmmppEndSignData2 = some bittt_node_rmmppmmmmppEndFacts2 := by
  decide +kernel

def bittt_node_rmmppmmmmppEndSignData3 : List SignStep := (bittt_node_rmmppmmmmppEnd.signs.drop 16).take 8
def bittt_node_rmmppmmmmppEndFacts3 : List SFact := bittt_node_rmmppmmmmppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmppEndFacts2
theorem bittt_node_rmmppmmmmppEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppmmmmppEndInput bittt_node_rmmppmmmmppEndFacts2 bittt_node_rmmppmmmmppEndSignData3 = some bittt_node_rmmppmmmmppEndFacts3 := by
  decide +kernel

def bittt_node_rmmppmmmmppEndSignData4 : List SignStep := (bittt_node_rmmppmmmmppEnd.signs.drop 24).take 8
def bittt_node_rmmppmmmmppEndFacts4 : List SFact := bittt_node_rmmppmmmmppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmppEndFacts3
theorem bittt_node_rmmppmmmmppEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppmmmmppEndInput bittt_node_rmmppmmmmppEndFacts3 bittt_node_rmmppmmmmppEndSignData4 = some bittt_node_rmmppmmmmppEndFacts4 := by
  decide +kernel

def bittt_node_rmmppmmmmppEndSignData5 : List SignStep := (bittt_node_rmmppmmmmppEnd.signs.drop 32).take 8
def bittt_node_rmmppmmmmppEndFacts5 : List SFact := bittt_node_rmmppmmmmppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmppEndFacts4
theorem bittt_node_rmmppmmmmppEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppmmmmppEndInput bittt_node_rmmppmmmmppEndFacts4 bittt_node_rmmppmmmmppEndSignData5 = some bittt_node_rmmppmmmmppEndFacts5 := by
  decide +kernel

def bittt_node_rmmppmmmmppEndSignData6 : List SignStep := (bittt_node_rmmppmmmmppEnd.signs.drop 40).take 2
def bittt_node_rmmppmmmmppEndFacts6 : List SFact := bittt_node_rmmppmmmmppEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmppEndFacts5
theorem bittt_node_rmmppmmmmppEndSigns6_checked :
    replaySigns .bittt bittt_node_rmmppmmmmppEndInput bittt_node_rmmppmmmmppEndFacts5 bittt_node_rmmppmmmmppEndSignData6 = some bittt_node_rmmppmmmmppEndFacts6 := by
  decide +kernel

theorem bittt_node_rmmppmmmmppEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppmmmmppEndInput bittt_node_rmmppmmmmppEndFacts0 bittt_node_rmmppmmmmppEnd.signs = some bittt_node_rmmppmmmmppEndFacts6 := by
  let chunks := bittt_node_rmmppmmmmppEndSignData1 ++ (bittt_node_rmmppmmmmppEndSignData2 ++ (bittt_node_rmmppmmmmppEndSignData3 ++ (bittt_node_rmmppmmmmppEndSignData4 ++ (bittt_node_rmmppmmmmppEndSignData5 ++ (bittt_node_rmmppmmmmppEndSignData6)))))
  have hSteps : chunks = bittt_node_rmmppmmmmppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppmmmmppEndInput bittt_node_rmmppmmmmppEndFacts0 steps = some bittt_node_rmmppmmmmppEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmmppmmmmppEndSigns1_checked (replaySigns_compose bittt_node_rmmppmmmmppEndSigns2_checked (replaySigns_compose bittt_node_rmmppmmmmppEndSigns3_checked (replaySigns_compose bittt_node_rmmppmmmmppEndSigns4_checked (replaySigns_compose bittt_node_rmmppmmmmppEndSigns5_checked (bittt_node_rmmppmmmmppEndSigns6_checked))))))

theorem bittt_node_rmmppmmmmppEnd_checked : bittt_node_rmmppmmmmppEnd.check .bittt bittt_node_rmmppmmmmppEndInput (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rmmppmmmmppEndSigns_checked
  decide +kernel

def bittt_node_rmmppmmmmpp : Branch :=
  .geometry bittt_node_rmmppmmmmppEnd

theorem bittt_node_rmmppmmmmpp_checked : bittt_node_rmmppmmmmpp.check .bittt [((mkRat (222427) 500000), (mkRat (892759) 1000000)), ((mkRat (54641) 125000), (mkRat (892759) 1000000)), ((mkRat (104169) 1000000), (mkRat (13297) 62500)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (58247) 500000), (mkRat (209057) 1000000)), ((mkRat (22559) 100000), (mkRat (21787) 40000)), ((mkRat (176919) 500000), (mkRat (638297) 1000000)), ((mkRat (399967) 1000000), (mkRat (174931) 250000)), ((mkRat (749791) 1000000), 1), ((mkRat (53593) 100000), (mkRat (880153) 1000000)), ((mkRat (105507) 200000), (mkRat (880157) 1000000)), ((mkRat (181229) 200000), 1), ((mkRat (364909) 500000), (mkRat (864131) 1000000)), ((mkRat (85963) 250000), (mkRat (171543) 250000))] (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  change bittt_node_rmmppmmmmppEnd.check .bittt bittt_node_rmmppmmmmppEndInput (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true
  rw [bittt_node_rmmppmmmmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
