module

public import Heilbronn.Ten.OneCorner.TopTriple.Tables.Mmmm.RmmppppppParts.Part7

/-! Checked leaf rmmpppppp of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

theorem mmmm_node_rmmppppppEndSeeds6_checked :
    (listSlice mmmm_node_rmmppppppEnd.area.seeds (48,5)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmppppppEndInput mmmm_node_rmmppppppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppEndSeeds_checked : mmmm_node_rmmppppppEnd.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmppppppEndInput mmmm_node_rmmppppppEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmppppppEndSeeds0_checked, mmmm_node_rmmppppppEndSeeds1_checked, mmmm_node_rmmppppppEndSeeds2_checked, mmmm_node_rmmppppppEndSeeds3_checked, mmmm_node_rmmppppppEndSeeds4_checked, mmmm_node_rmmppppppEndSeeds5_checked, mmmm_node_rmmppppppEndSeeds6_checked]

def mmmm_node_rmmppppppEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (408881) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (197395889251) 500000000000))⟩,
    ⟨18, true, ((mkRat (348350665641) 1000000000000))⟩,
    ⟨19, true, ((mkRat (189369555221) 1000000000000))⟩,
    ⟨34, true, ((mkRat (192853122669) 200000000000))⟩,
    ⟨37, true, ((mkRat (78723) 100000))⟩,
    ⟨38, true, ((mkRat (293945105603) 500000000000))⟩,
    ⟨39, true, ((mkRat (85585795817) 125000000000))⟩,
    ⟨47, true, ((mkRat (739107) 1000000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨134, true, ((mkRat (57493437369) 100000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (194013662589) 250000000000))⟩,
    ⟨138, true, ((mkRat (261759643799) 500000000000))⟩,
    ⟨148, true, ((mkRat (375178009459) 1000000000000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (351182419083) 500000000000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (51990944267) 200000000000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (65214266841) 500000000000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨17, false, ((mkRat (482131) 1000000))⟩,
    ⟨18, false, ((mkRat (216076168139) 500000000000))⟩,
    ⟨27, false, ((mkRat (894997) 1000000))⟩,
    ⟨36, false, ((mkRat (58239388201) 125000000000))⟩,
    ⟨39, false, ((mkRat (92735896163) 125000000000))⟩,
    ⟨47, false, ((mkRat (166742991787) 200000000000))⟩,
    ⟨48, false, ((mkRat (1200009807) 1562500000))⟩,
    ⟨49, false, ((mkRat (71558832071) 200000000000))⟩,
    ⟨79, false, ((mkRat (351835839937) 1000000000000))⟩,
    ⟨89, false, ((mkRat (46236406701) 125000000000))⟩,
    ⟨137, false, ((mkRat (112143) 125000))⟩,
    ⟨147, false, ((mkRat (49677861529) 100000000000))⟩,
    ⟨148, false, ((mkRat (473455355057) 1000000000000))⟩,
    ⟨247, false, ((mkRat (164809) 200000))⟩,
    ⟨348, false, ((mkRat (459823207597) 1000000000000))⟩,
    ⟨367, false, ((mkRat (73183736799) 125000000000))⟩,
    ⟨378, false, ((mkRat (16601537577) 125000000000))⟩,
    ⟨478, false, ((mkRat (696977261) 3125000000))⟩,
    ⟨479, false, ((mkRat (39171967929) 200000000000))⟩,
    ⟨389, false, ((mkRat (8557) 31250))⟩,
    ⟨367, true, ((mkRat (222977) 500000))⟩,
    ⟨16, true, ((mkRat (15441) 100000))⟩,
    ⟨79, true, ((mkRat (58761) 200000))⟩,
    ⟨67, false, ((mkRat (132489) 1000000))⟩,
    ⟨68, false, ((mkRat (42963) 250000))⟩,
    ⟨348, true, ((mkRat (215513) 500000))⟩,
    ⟨49, true, ((mkRat (167693) 500000))⟩,
    ⟨149, true, ((mkRat (192161) 1000000))⟩,
    ⟨479, true, ((mkRat (83371) 500000))⟩,
    ⟨167, true, ((mkRat (133889) 1000000))⟩,
    ⟨478, true, ((mkRat (18723) 125000))⟩,
    ⟨379, true, ((mkRat (402013) 1000000))⟩,
    ⟨78, true, ((mkRat (47497) 500000))⟩,
    ⟨178, true, ((mkRat (144541) 1000000))⟩,
    ⟨378, true, ((mkRat (95227) 1000000))⟩,
    ⟨89, false, ((mkRat (361057) 1000000))⟩,
    ⟨789, false, ((mkRat (121143) 1000000))⟩,
    ⟨389, true, ((mkRat (250487) 1000000))⟩,
    ⟨679, true, ((mkRat (29927) 250000))⟩,
    ⟨479, true, ((mkRat (168123) 1000000))⟩,
    ⟨19, true, ((mkRat (50953) 250000))⟩,
    ⟨147, true, ((mkRat (2609) 6250))⟩,
    ⟨79, false, ((mkRat (169647) 500000))⟩,
    ⟨167, true, ((mkRat (33081) 200000))⟩,
    ⟨68, true, ((mkRat (53251) 500000))⟩,
    ⟨146, true, ((mkRat (99951) 500000))⟩,
    ⟨137, false, ((mkRat (887121) 1000000))⟩,
    ⟨147, true, ((mkRat (28691) 62500))⟩,
    ⟨368, true, ((mkRat (301127) 1000000))⟩,
    ⟨468, true, ((mkRat (5777) 20000))⟩,
    ⟨679, true, ((mkRat (32257) 250000))⟩,
    ⟨18, true, ((mkRat (44239) 125000))⟩,
    ⟨79, false, ((mkRat (165103) 500000))⟩,
    ⟨89, false, ((mkRat (339621) 1000000))⟩,
    ⟨79, true, ((mkRat (78757) 250000))⟩,
    ⟨679, false, ((mkRat (72103) 500000))⟩,
    ⟨89, true, ((mkRat (13279) 40000))⟩,
    ⟨789, true, ((mkRat (116677) 1000000))⟩,
    ⟨79, false, ((mkRat (65417) 200000))⟩,
    ⟨78, true, ((mkRat (130669) 1000000))⟩,
    ⟨68, true, ((mkRat (27529) 250000))⟩,
    ⟨679, true, ((mkRat (3731) 25000))⟩]
theorem mmmm_node_rmmppppppEndRecords_eq : mmmm_node_rmmppppppEndRecords = mmmm_node_rmmppppppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rmmppppppEndArea0_checked :
    mmmm_node_rmmppppppEnd.area.checkSlice .mmmm mmmm_node_rmmppppppEndInput mmmm_node_rmmppppppEndFacts4 mmmm_node_rmmppppppEndRecords (0,12) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppEndArea1_checked :
    mmmm_node_rmmppppppEnd.area.checkSlice .mmmm mmmm_node_rmmppppppEndInput mmmm_node_rmmppppppEndFacts4 mmmm_node_rmmppppppEndRecords (12,12) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppEndArea2_checked :
    mmmm_node_rmmppppppEnd.area.checkSlice .mmmm mmmm_node_rmmppppppEndInput mmmm_node_rmmppppppEndFacts4 mmmm_node_rmmppppppEndRecords (24,12) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppEndArea3_checked :
    mmmm_node_rmmppppppEnd.area.checkSlice .mmmm mmmm_node_rmmppppppEndInput mmmm_node_rmmppppppEndFacts4 mmmm_node_rmmppppppEndRecords (36,7) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppEndArea_checked :
    mmmm_node_rmmppppppEnd.area.check .mmmm mmmm_node_rmmppppppEndInput mmmm_node_rmmppppppEndFacts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rmmppppppEndRecords [(0, 12), (12, 12), (24, 12), (36, 7)] mmmm_node_rmmppppppEndRecords_eq (by decide +kernel) mmmm_node_rmmppppppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmppppppEndArea0_checked, mmmm_node_rmmppppppEndArea1_checked, mmmm_node_rmmppppppEndArea2_checked, mmmm_node_rmmppppppEndArea3_checked]

theorem mmmm_node_rmmppppppEnd_checked : mmmm_node_rmmppppppEnd.check .mmmm mmmm_node_rmmppppppEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))) = true := by
  apply AreaLeaf.check_of_parts mmmm_node_rmmppppppEndSigns_checked mmmm_node_rmmppppppEndArea_checked
  rw [← mmmm_node_rmmppppppEndRecords_eq]
  decide +kernel

def mmmm_node_rmmpppppp : Branch :=
  .refine mmmm_node_rmmppppppStage0 (.area mmmm_node_rmmppppppEnd)

theorem mmmm_node_rmmpppppp_checked : mmmm_node_rmmpppppp.check .mmmm [((mkRat (408881) 1000000), (mkRat (107671) 125000)), ((mkRat (418913) 1000000), (mkRat (182913) 200000)), ((mkRat (101687) 1000000), (mkRat (222003) 1000000)), ((mkRat (53983) 500000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (68567) 250000), (mkRat (547497) 1000000)), ((mkRat (333979) 1000000), (mkRat (15209) 25000)), ((mkRat (220129) 250000), 1), ((mkRat (219921) 250000), 1), ((mkRat (764339) 1000000), (mkRat (448237) 500000)), ((mkRat (325747) 500000), (mkRat (12824) 15625)), ((mkRat (196377) 500000), (mkRat (278779) 500000)), ((mkRat (325747) 500000), (mkRat (12771) 15625))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))) = true := by
  change mmmm_node_rmmppppppStage0.check .mmmm mmmm_node_rmmppppppStage0Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))) && (mmmm_node_rmmppppppEnd.check .mmmm mmmm_node_rmmppppppEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))))) = true
  rw [mmmm_node_rmmppppppStage0_checked, mmmm_node_rmmppppppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
