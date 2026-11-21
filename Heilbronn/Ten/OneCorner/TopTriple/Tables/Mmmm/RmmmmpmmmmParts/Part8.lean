module

public import Heilbronn.Ten.OneCorner.TopTriple.Tables.Mmmm.RmmmmpmmmmParts.Part7

/-! Checked leaf rmmmmpmmmm of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

theorem mmmm_node_rmmmmpmmmm_checked : mmmm_node_rmmmmpmmmm.check .mmmm [((mkRat (387871) 500000), (mkRat (455773) 500000)), ((mkRat (409321) 1000000), (mkRat (395909) 500000)), ((mkRat (7339) 62500), (mkRat (227153) 1000000)), ((mkRat (51011) 500000), (mkRat (106833) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (176249) 1000000), (mkRat (18443) 40000)), ((mkRat (151639) 500000), (mkRat (690053) 1000000)), ((mkRat (222089) 250000), 1), ((mkRat (890271) 1000000), 1), ((mkRat (32751) 40000), (mkRat (894627) 1000000)), ((mkRat (76841) 125000), (mkRat (24489) 31250)), ((mkRat (235419) 500000), (mkRat (128087) 200000)), ((mkRat (574387) 1000000), (mkRat (18507) 25000))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))))) = true := by
  change mmmm_node_rmmmmpmmmmEnd.check .mmmm [((mkRat (387871) 500000), (mkRat (455773) 500000)), ((mkRat (409321) 1000000), (mkRat (395909) 500000)), ((mkRat (7339) 62500), (mkRat (227153) 1000000)), ((mkRat (51011) 500000), (mkRat (106833) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (176249) 1000000), (mkRat (18443) 40000)), ((mkRat (151639) 500000), (mkRat (690053) 1000000)), ((mkRat (222089) 250000), 1), ((mkRat (890271) 1000000), 1), ((mkRat (32751) 40000), (mkRat (894627) 1000000)), ((mkRat (76841) 125000), (mkRat (24489) 31250)), ((mkRat (235419) 500000), (mkRat (128087) 200000)), ((mkRat (574387) 1000000), (mkRat (18507) 25000))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))))) = true
  rw [mmmm_node_rmmmmpmmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
