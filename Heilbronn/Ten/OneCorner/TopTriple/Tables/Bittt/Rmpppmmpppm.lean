module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmpppm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmpppmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-92010016893) 226750000000)),
    .box (0, 4, 6) false ((mkRat (-41534220869) 226750000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .box (1, 2, 9) true ((mkRat (-18263) 500000)),
    .box (1, 3, 9) true ((mkRat (10156761809) 113375000000)),
    .box (1, 5, 7) true ((mkRat (2978220549) 40000000000)),
    .box (1, 5, 8) true ((mkRat (-2888379931) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (2347726991) 50000000000)),
    .box (1, 6, 8) true ((mkRat (18142798633) 500000000000)),
    .box (2, 5, 7) false ((mkRat (17959611013) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (43827178931) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (693016749) 40000000000)),
    .box (6, 7, 9) true ((mkRat (4622860827) 50000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 9), [], 4, ((4, 5, 9), true)⟩ 8 4 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 9), [], 6, ((1, 6, 9), true)⟩ false ((mkRat (119307183) 500000000)),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), true),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 1, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 1, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨5, 0, 1, 7, 9⟩ ((5, 7, 9), true),
    .plucker ⟨7, 0, 2, 3, 9⟩ ((2, 7, 9), true)],
   .cluster 0 3 8 9 5 6⟩

def bittt_node_rmpppmmpppmEndInput : Box := [((mkRat (347) 500), 1), ((mkRat (485339) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (113349) 500000), (mkRat (595271) 1000000)), ((mkRat (311729) 1000000), (mkRat (311971) 500000)), ((mkRat (393183) 1000000), (mkRat (907) 1000)), ((mkRat (32391) 250000), (mkRat (521869) 1000000)), ((mkRat (369411) 500000), 1), ((mkRat (481969) 1000000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (788643) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]

def bittt_node_rmpppmmpppmEndFacts0 : List SFact := (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))

def bittt_node_rmpppmmpppmEndSignData1 : List SignStep := (bittt_node_rmpppmmpppmEnd.signs.drop 0).take 8
def bittt_node_rmpppmmpppmEndFacts1 : List SFact := bittt_node_rmpppmmpppmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpppmEndFacts0
theorem bittt_node_rmpppmmpppmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppmmpppmEndInput bittt_node_rmpppmmpppmEndFacts0 bittt_node_rmpppmmpppmEndSignData1 = some bittt_node_rmpppmmpppmEndFacts1 := by
  decide +kernel

def bittt_node_rmpppmmpppmEndSignData2 : List SignStep := (bittt_node_rmpppmmpppmEnd.signs.drop 8).take 8
def bittt_node_rmpppmmpppmEndFacts2 : List SFact := bittt_node_rmpppmmpppmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpppmEndFacts1
theorem bittt_node_rmpppmmpppmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppmmpppmEndInput bittt_node_rmpppmmpppmEndFacts1 bittt_node_rmpppmmpppmEndSignData2 = some bittt_node_rmpppmmpppmEndFacts2 := by
  decide +kernel

def bittt_node_rmpppmmpppmEndSignData3 : List SignStep := (bittt_node_rmpppmmpppmEnd.signs.drop 16).take 8
def bittt_node_rmpppmmpppmEndFacts3 : List SFact := bittt_node_rmpppmmpppmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpppmEndFacts2
theorem bittt_node_rmpppmmpppmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppmmpppmEndInput bittt_node_rmpppmmpppmEndFacts2 bittt_node_rmpppmmpppmEndSignData3 = some bittt_node_rmpppmmpppmEndFacts3 := by
  decide +kernel

def bittt_node_rmpppmmpppmEndSignData4 : List SignStep := (bittt_node_rmpppmmpppmEnd.signs.drop 24).take 8
def bittt_node_rmpppmmpppmEndFacts4 : List SFact := bittt_node_rmpppmmpppmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpppmEndFacts3
theorem bittt_node_rmpppmmpppmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppmmpppmEndInput bittt_node_rmpppmmpppmEndFacts3 bittt_node_rmpppmmpppmEndSignData4 = some bittt_node_rmpppmmpppmEndFacts4 := by
  decide +kernel

def bittt_node_rmpppmmpppmEndSignData5 : List SignStep := (bittt_node_rmpppmmpppmEnd.signs.drop 32).take 8
def bittt_node_rmpppmmpppmEndFacts5 : List SFact := bittt_node_rmpppmmpppmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpppmEndFacts4
theorem bittt_node_rmpppmmpppmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppmmpppmEndInput bittt_node_rmpppmmpppmEndFacts4 bittt_node_rmpppmmpppmEndSignData5 = some bittt_node_rmpppmmpppmEndFacts5 := by
  decide +kernel

theorem bittt_node_rmpppmmpppmEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppmmpppmEndInput bittt_node_rmpppmmpppmEndFacts0 bittt_node_rmpppmmpppmEnd.signs = some bittt_node_rmpppmmpppmEndFacts5 := by
  let chunks := bittt_node_rmpppmmpppmEndSignData1 ++ (bittt_node_rmpppmmpppmEndSignData2 ++ (bittt_node_rmpppmmpppmEndSignData3 ++ (bittt_node_rmpppmmpppmEndSignData4 ++ (bittt_node_rmpppmmpppmEndSignData5))))
  have hSteps : chunks = bittt_node_rmpppmmpppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmpppmEndInput bittt_node_rmpppmmpppmEndFacts0 steps = some bittt_node_rmpppmmpppmEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmpppmEndSigns1_checked (replaySigns_compose bittt_node_rmpppmmpppmEndSigns2_checked (replaySigns_compose bittt_node_rmpppmmpppmEndSigns3_checked (replaySigns_compose bittt_node_rmpppmmpppmEndSigns4_checked (bittt_node_rmpppmmpppmEndSigns5_checked)))))

theorem bittt_node_rmpppmmpppmEnd_checked : bittt_node_rmpppmmpppmEnd.check .bittt bittt_node_rmpppmmpppmEndInput (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rmpppmmpppmEndSigns_checked
  decide +kernel

def bittt_node_rmpppmmpppm : Branch :=
  .geometry bittt_node_rmpppmmpppmEnd

theorem bittt_node_rmpppmmpppm_checked : bittt_node_rmpppmmpppm.check .bittt [((mkRat (347) 500), 1), ((mkRat (485339) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (113349) 500000), (mkRat (595271) 1000000)), ((mkRat (311729) 1000000), (mkRat (311971) 500000)), ((mkRat (393183) 1000000), (mkRat (907) 1000)), ((mkRat (32391) 250000), (mkRat (521869) 1000000)), ((mkRat (369411) 500000), 1), ((mkRat (481969) 1000000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (788643) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))] (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  change bittt_node_rmpppmmpppmEnd.check .bittt bittt_node_rmpppmmpppmEndInput (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true
  rw [bittt_node_rmpppmmpppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
