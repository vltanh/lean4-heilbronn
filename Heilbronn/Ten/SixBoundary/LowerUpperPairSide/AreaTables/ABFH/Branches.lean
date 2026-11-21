module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RStage0.Signs
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RStage0.Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RStage1.Signs
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RStage1.Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmmStage0.Signs
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmmmStage0.Signs
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmmmStage0.Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmmmStage1.Signs
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmmpStage0.Signs
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmmpStage0.Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmmpStage1.Signs
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmpmStage0.Signs
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmpmStage0.Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmpmStage1.Signs
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmppStage0.Signs
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmppStage0.Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmppStage1.Signs
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmppmmStage0.Signs
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmppmmStage0.Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmppmmStage1.Signs
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmppmpStage0.Signs
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpppmStage0.Signs
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpppmStage0.Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpppmStage1.Signs
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpppmStage1.Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmppppStage0.Signs
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmmmStage0.Signs
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmmmStage0.Weights
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmmpStage0.Signs
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmmpStage0.Weights
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmpmStage0.Signs
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmppmStage0.Signs
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmppmStage0.Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmppmStage1.Signs
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmpppStage0.Signs
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RppStage0.Signs

/-! The complete sign and coordinate division for the AB/FH crossing. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (valid)

set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "V" => hull a h b c e f X
local notation "phys" => physical a h b c e f X

private theorem root_signs (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5) :
    AllHold (SFact.Holds W) (baseSigns ++ signsABFH) :=
  (baseSigns_hold S).append (signsABFH_hold S hc)

private theorem sign_cases (S : Setting a h b c e f X) (t : Bracket) (hv : valid t = true)
    (hab : t.1 ≠ t.2.1) (hbc : t.2.1 ≠ t.2.2) (hac : t.1 ≠ t.2.2) :
    SFact.Holds W (t.fact false) ∨ SFact.Holds W (t.fact true) := by
  simp only [valid,decide_eq_true_eq] at hv
  have hn : t.eval W ≠ 0 := S.domain.nonzero hv.1 hv.2.1 hv.2.2 hab hbc hac
  rcases lt_or_gt_of_ne hn with h | h
  · exact Or.inl (Bracket.fact_intro t false h)
  · exact Or.inr (Bracket.fact_intro t true h)

private theorem excluded_rmm (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) false))
    (hAER : SFact.Holds W (Bracket.fact (0,3,8) false)) : False := by
  have ha0 : AllHold (SFact.Holds W) [Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false] := by
    simp only [AllHold,List.forall_mem_cons]
    exact ⟨hAEQ, hAER, List.forall_mem_nil _⟩
  have ht0 : AllHold (SFact.Holds W) RmmStage0.Signs.holds0 := (root_signs S hc).append ha0
  have hs0 := RmmStage0.Signs.signs_hold S hc ht0
  exact RmmStage0.excluded S hb hs0

private theorem excluded_rmpmmm (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) false))
    (hAER : SFact.Holds W (Bracket.fact (0,3,8) true))
    (hAFR : SFact.Holds W (Bracket.fact (0,4,8) false))
    (hEHR : SFact.Holds W (Bracket.fact (3,5,8) false))
    (hAQS : SFact.Holds W (Bracket.fact (0,7,9) false)) : False := by
  have ha0 : AllHold (SFact.Holds W) [Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false] := by
    simp only [AllHold,List.forall_mem_cons]
    exact ⟨hAEQ, hAER, hAFR, hEHR, hAQS, List.forall_mem_nil _⟩
  have ht0 : AllHold (SFact.Holds W) RmpmmmStage0.Signs.holds0 := (root_signs S hc).append ha0
  have hs0 := RmpmmmStage0.Signs.signs_hold S hc ht0
  have hb0 := RmpmmmStage0.Coordinates.refined S hb hs0
  have ha1 : AllHold (SFact.Holds W) [Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false] := by
    simp only [AllHold,List.forall_mem_cons]
    exact ⟨hAEQ, hAER, hAFR, hEHR, hAQS, List.forall_mem_nil _⟩
  have ht1 : AllHold (SFact.Holds W) RmpmmmStage1.Signs.holds0 := (root_signs S hc).append ha1
  have hs1 := RmpmmmStage1.Signs.signs_hold S hc hb0 ht1
  exact RmpmmmStage1.excluded S hb0 hs1

private theorem excluded_rmpmmp (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) false))
    (hAER : SFact.Holds W (Bracket.fact (0,3,8) true))
    (hAFR : SFact.Holds W (Bracket.fact (0,4,8) false))
    (hEHR : SFact.Holds W (Bracket.fact (3,5,8) false))
    (hAQS : SFact.Holds W (Bracket.fact (0,7,9) true)) : False := by
  have ha0 : AllHold (SFact.Holds W) [Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true] := by
    simp only [AllHold,List.forall_mem_cons]
    exact ⟨hAEQ, hAER, hAFR, hEHR, hAQS, List.forall_mem_nil _⟩
  have ht0 : AllHold (SFact.Holds W) RmpmmpStage0.Signs.holds0 := (root_signs S hc).append ha0
  have hs0 := RmpmmpStage0.Signs.signs_hold S hc ht0
  have hb0 := RmpmmpStage0.Coordinates.refined S hb hs0
  have ha1 : AllHold (SFact.Holds W) [Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true] := by
    simp only [AllHold,List.forall_mem_cons]
    exact ⟨hAEQ, hAER, hAFR, hEHR, hAQS, List.forall_mem_nil _⟩
  have ht1 : AllHold (SFact.Holds W) RmpmmpStage1.Signs.holds0 := (root_signs S hc).append ha1
  have hs1 := RmpmmpStage1.Signs.signs_hold S hc hb0 ht1
  exact RmpmmpStage1.excluded S hb0 hs1

private theorem excluded_rmpmm (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) false))
    (hAER : SFact.Holds W (Bracket.fact (0,3,8) true))
    (hAFR : SFact.Holds W (Bracket.fact (0,4,8) false))
    (hEHR : SFact.Holds W (Bracket.fact (3,5,8) false)) : False := by
  rcases sign_cases S (0,7,9) (by decide) (by decide) (by decide) (by decide) with hAQS | hAQS
  · exact excluded_rmpmmm S hc hb hAEQ hAER hAFR hEHR hAQS
  · exact excluded_rmpmmp S hc hb hAEQ hAER hAFR hEHR hAQS

private theorem excluded_rmpmpm (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) false))
    (hAER : SFact.Holds W (Bracket.fact (0,3,8) true))
    (hAFR : SFact.Holds W (Bracket.fact (0,4,8) false))
    (hEHR : SFact.Holds W (Bracket.fact (3,5,8) true))
    (hAQS : SFact.Holds W (Bracket.fact (0,7,9) false)) : False := by
  have ha0 : AllHold (SFact.Holds W) [Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false] := by
    simp only [AllHold,List.forall_mem_cons]
    exact ⟨hAEQ, hAER, hAFR, hEHR, hAQS, List.forall_mem_nil _⟩
  have ht0 : AllHold (SFact.Holds W) RmpmpmStage0.Signs.holds0 := (root_signs S hc).append ha0
  have hs0 := RmpmpmStage0.Signs.signs_hold S hc ht0
  have hb0 := RmpmpmStage0.Coordinates.refined S hb hs0
  have ha1 : AllHold (SFact.Holds W) [Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false] := by
    simp only [AllHold,List.forall_mem_cons]
    exact ⟨hAEQ, hAER, hAFR, hEHR, hAQS, List.forall_mem_nil _⟩
  have ht1 : AllHold (SFact.Holds W) RmpmpmStage1.Signs.holds0 := (root_signs S hc).append ha1
  have hs1 := RmpmpmStage1.Signs.signs_hold S hc hb0 ht1
  exact RmpmpmStage1.excluded S hb0 hs1

private theorem excluded_rmpmpp (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) false))
    (hAER : SFact.Holds W (Bracket.fact (0,3,8) true))
    (hAFR : SFact.Holds W (Bracket.fact (0,4,8) false))
    (hEHR : SFact.Holds W (Bracket.fact (3,5,8) true))
    (hAQS : SFact.Holds W (Bracket.fact (0,7,9) true)) : False := by
  have ha0 : AllHold (SFact.Holds W) [Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true] := by
    simp only [AllHold,List.forall_mem_cons]
    exact ⟨hAEQ, hAER, hAFR, hEHR, hAQS, List.forall_mem_nil _⟩
  have ht0 : AllHold (SFact.Holds W) RmpmppStage0.Signs.holds0 := (root_signs S hc).append ha0
  have hs0 := RmpmppStage0.Signs.signs_hold S hc ht0
  have hb0 := RmpmppStage0.Coordinates.refined S hb hs0
  have ha1 : AllHold (SFact.Holds W) [Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true] := by
    simp only [AllHold,List.forall_mem_cons]
    exact ⟨hAEQ, hAER, hAFR, hEHR, hAQS, List.forall_mem_nil _⟩
  have ht1 : AllHold (SFact.Holds W) RmpmppStage1.Signs.holds0 := (root_signs S hc).append ha1
  have hs1 := RmpmppStage1.Signs.signs_hold S hc hb0 ht1
  exact RmpmppStage1.excluded S hb0 hs1

private theorem excluded_rmpmp (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) false))
    (hAER : SFact.Holds W (Bracket.fact (0,3,8) true))
    (hAFR : SFact.Holds W (Bracket.fact (0,4,8) false))
    (hEHR : SFact.Holds W (Bracket.fact (3,5,8) true)) : False := by
  rcases sign_cases S (0,7,9) (by decide) (by decide) (by decide) (by decide) with hAQS | hAQS
  · exact excluded_rmpmpm S hc hb hAEQ hAER hAFR hEHR hAQS
  · exact excluded_rmpmpp S hc hb hAEQ hAER hAFR hEHR hAQS

private theorem excluded_rmpm (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) false))
    (hAER : SFact.Holds W (Bracket.fact (0,3,8) true))
    (hAFR : SFact.Holds W (Bracket.fact (0,4,8) false)) : False := by
  rcases sign_cases S (3,5,8) (by decide) (by decide) (by decide) (by decide) with hEHR | hEHR
  · exact excluded_rmpmm S hc hb hAEQ hAER hAFR hEHR
  · exact excluded_rmpmp S hc hb hAEQ hAER hAFR hEHR

private theorem excluded_rmppmm (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) false))
    (hAER : SFact.Holds W (Bracket.fact (0,3,8) true))
    (hAFR : SFact.Holds W (Bracket.fact (0,4,8) true))
    (hEHR : SFact.Holds W (Bracket.fact (3,5,8) false))
    (hAQS : SFact.Holds W (Bracket.fact (0,7,9) false)) : False := by
  have ha0 : AllHold (SFact.Holds W) [Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false] := by
    simp only [AllHold,List.forall_mem_cons]
    exact ⟨hAEQ, hAER, hAFR, hEHR, hAQS, List.forall_mem_nil _⟩
  have ht0 : AllHold (SFact.Holds W) RmppmmStage0.Signs.holds0 := (root_signs S hc).append ha0
  have hs0 := RmppmmStage0.Signs.signs_hold S hc ht0
  have hb0 := RmppmmStage0.Coordinates.refined S hb hs0
  have ha1 : AllHold (SFact.Holds W) [Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false] := by
    simp only [AllHold,List.forall_mem_cons]
    exact ⟨hAEQ, hAER, hAFR, hEHR, hAQS, List.forall_mem_nil _⟩
  have ht1 : AllHold (SFact.Holds W) RmppmmStage1.Signs.holds0 := (root_signs S hc).append ha1
  have hs1 := RmppmmStage1.Signs.signs_hold S hc ht1
  exact RmppmmStage1.excluded S hb0 hs1

private theorem excluded_rmppmp (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) false))
    (hAER : SFact.Holds W (Bracket.fact (0,3,8) true))
    (hAFR : SFact.Holds W (Bracket.fact (0,4,8) true))
    (hEHR : SFact.Holds W (Bracket.fact (3,5,8) false))
    (hAQS : SFact.Holds W (Bracket.fact (0,7,9) true)) : False := by
  have ha0 : AllHold (SFact.Holds W) [Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true] := by
    simp only [AllHold,List.forall_mem_cons]
    exact ⟨hAEQ, hAER, hAFR, hEHR, hAQS, List.forall_mem_nil _⟩
  have ht0 : AllHold (SFact.Holds W) RmppmpStage0.Signs.holds0 := (root_signs S hc).append ha0
  have hs0 := RmppmpStage0.Signs.signs_hold S hc ht0
  exact RmppmpStage0.excluded S hb hs0

private theorem excluded_rmppm (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) false))
    (hAER : SFact.Holds W (Bracket.fact (0,3,8) true))
    (hAFR : SFact.Holds W (Bracket.fact (0,4,8) true))
    (hEHR : SFact.Holds W (Bracket.fact (3,5,8) false)) : False := by
  rcases sign_cases S (0,7,9) (by decide) (by decide) (by decide) (by decide) with hAQS | hAQS
  · exact excluded_rmppmm S hc hb hAEQ hAER hAFR hEHR hAQS
  · exact excluded_rmppmp S hc hb hAEQ hAER hAFR hEHR hAQS

private theorem excluded_rmpppm (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) false))
    (hAER : SFact.Holds W (Bracket.fact (0,3,8) true))
    (hAFR : SFact.Holds W (Bracket.fact (0,4,8) true))
    (hEHR : SFact.Holds W (Bracket.fact (3,5,8) true))
    (hAQS : SFact.Holds W (Bracket.fact (0,7,9) false)) : False := by
  have ha0 : AllHold (SFact.Holds W) [Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false] := by
    simp only [AllHold,List.forall_mem_cons]
    exact ⟨hAEQ, hAER, hAFR, hEHR, hAQS, List.forall_mem_nil _⟩
  have ht0 : AllHold (SFact.Holds W) RmpppmStage0.Signs.holds0 := (root_signs S hc).append ha0
  have hs0 := RmpppmStage0.Signs.signs_hold S hc ht0
  have hb0 := RmpppmStage0.Coordinates.refined S hb hs0
  have ha1 : AllHold (SFact.Holds W) [Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false] := by
    simp only [AllHold,List.forall_mem_cons]
    exact ⟨hAEQ, hAER, hAFR, hEHR, hAQS, List.forall_mem_nil _⟩
  have ht1 : AllHold (SFact.Holds W) RmpppmStage1.Signs.holds0 := (root_signs S hc).append ha1
  have hs1 := RmpppmStage1.Signs.signs_hold S hc hb0 ht1
  exact RmpppmStage1.Coordinates.excluded S hb0 hs1

private theorem excluded_rmpppp (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) false))
    (hAER : SFact.Holds W (Bracket.fact (0,3,8) true))
    (hAFR : SFact.Holds W (Bracket.fact (0,4,8) true))
    (hEHR : SFact.Holds W (Bracket.fact (3,5,8) true))
    (hAQS : SFact.Holds W (Bracket.fact (0,7,9) true)) : False := by
  have ha0 : AllHold (SFact.Holds W) [Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true] := by
    simp only [AllHold,List.forall_mem_cons]
    exact ⟨hAEQ, hAER, hAFR, hEHR, hAQS, List.forall_mem_nil _⟩
  have ht0 : AllHold (SFact.Holds W) RmppppStage0.Signs.holds0 := (root_signs S hc).append ha0
  have hs0 := RmppppStage0.Signs.signs_hold S hc ht0
  exact RmppppStage0.excluded S hb hs0

private theorem excluded_rmppp (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) false))
    (hAER : SFact.Holds W (Bracket.fact (0,3,8) true))
    (hAFR : SFact.Holds W (Bracket.fact (0,4,8) true))
    (hEHR : SFact.Holds W (Bracket.fact (3,5,8) true)) : False := by
  rcases sign_cases S (0,7,9) (by decide) (by decide) (by decide) (by decide) with hAQS | hAQS
  · exact excluded_rmpppm S hc hb hAEQ hAER hAFR hEHR hAQS
  · exact excluded_rmpppp S hc hb hAEQ hAER hAFR hEHR hAQS

private theorem excluded_rmpp (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) false))
    (hAER : SFact.Holds W (Bracket.fact (0,3,8) true))
    (hAFR : SFact.Holds W (Bracket.fact (0,4,8) true)) : False := by
  rcases sign_cases S (3,5,8) (by decide) (by decide) (by decide) (by decide) with hEHR | hEHR
  · exact excluded_rmppm S hc hb hAEQ hAER hAFR hEHR
  · exact excluded_rmppp S hc hb hAEQ hAER hAFR hEHR

private theorem excluded_rmp (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) false))
    (hAER : SFact.Holds W (Bracket.fact (0,3,8) true)) : False := by
  rcases sign_cases S (0,4,8) (by decide) (by decide) (by decide) (by decide) with hAFR | hAFR
  · exact excluded_rmpm S hc hb hAEQ hAER hAFR
  · exact excluded_rmpp S hc hb hAEQ hAER hAFR

private theorem excluded_rm (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) false)) : False := by
  rcases sign_cases S (0,3,8) (by decide) (by decide) (by decide) (by decide) with hAER | hAER
  · exact excluded_rmm S hc hb hAEQ hAER
  · exact excluded_rmp S hc hb hAEQ hAER

private theorem excluded_rpmmm (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) true))
    (hAFQ : SFact.Holds W (Bracket.fact (0,4,7) false))
    (hEHR : SFact.Holds W (Bracket.fact (3,5,8) false))
    (hHQS : SFact.Holds W (Bracket.fact (5,7,9) false)) : False := by
  have ha0 : AllHold (SFact.Holds W) [Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false, Bracket.fact (3,5,8) false, Bracket.fact (5,7,9) false] := by
    simp only [AllHold,List.forall_mem_cons]
    exact ⟨hAEQ, hAFQ, hEHR, hHQS, List.forall_mem_nil _⟩
  have ht0 : AllHold (SFact.Holds W) RpmmmStage0.Signs.holds0 := (root_signs S hc).append ha0
  have hs0 := RpmmmStage0.Signs.signs_hold S hc hb ht0
  exact RpmmmStage0.Weights.excluded S hb hs0

private theorem excluded_rpmmp (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) true))
    (hAFQ : SFact.Holds W (Bracket.fact (0,4,7) false))
    (hEHR : SFact.Holds W (Bracket.fact (3,5,8) false))
    (hHQS : SFact.Holds W (Bracket.fact (5,7,9) true)) : False := by
  have ha0 : AllHold (SFact.Holds W) [Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false, Bracket.fact (3,5,8) false, Bracket.fact (5,7,9) true] := by
    simp only [AllHold,List.forall_mem_cons]
    exact ⟨hAEQ, hAFQ, hEHR, hHQS, List.forall_mem_nil _⟩
  have ht0 : AllHold (SFact.Holds W) RpmmpStage0.Signs.holds0 := (root_signs S hc).append ha0
  have hs0 := RpmmpStage0.Signs.signs_hold S hc hb ht0
  exact RpmmpStage0.Weights.excluded S hb hs0

private theorem excluded_rpmm (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) true))
    (hAFQ : SFact.Holds W (Bracket.fact (0,4,7) false))
    (hEHR : SFact.Holds W (Bracket.fact (3,5,8) false)) : False := by
  rcases sign_cases S (5,7,9) (by decide) (by decide) (by decide) (by decide) with hHQS | hHQS
  · exact excluded_rpmmm S hc hb hAEQ hAFQ hEHR hHQS
  · exact excluded_rpmmp S hc hb hAEQ hAFQ hEHR hHQS

private theorem excluded_rpmpm (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) true))
    (hAFQ : SFact.Holds W (Bracket.fact (0,4,7) false))
    (hEHR : SFact.Holds W (Bracket.fact (3,5,8) true))
    (hHQS : SFact.Holds W (Bracket.fact (5,7,9) false)) : False := by
  have ha0 : AllHold (SFact.Holds W) [Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (5,7,9) false] := by
    simp only [AllHold,List.forall_mem_cons]
    exact ⟨hAEQ, hAFQ, hEHR, hHQS, List.forall_mem_nil _⟩
  have ht0 : AllHold (SFact.Holds W) RpmpmStage0.Signs.holds0 := (root_signs S hc).append ha0
  have hs0 := RpmpmStage0.Signs.signs_hold S hc hb ht0
  exact RpmpmStage0.excluded S hb hs0

private theorem excluded_rpmppm (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) true))
    (hAFQ : SFact.Holds W (Bracket.fact (0,4,7) false))
    (hEHR : SFact.Holds W (Bracket.fact (3,5,8) true))
    (hHQS : SFact.Holds W (Bracket.fact (5,7,9) true))
    (hHRS : SFact.Holds W (Bracket.fact (5,8,9) false)) : False := by
  have ha0 : AllHold (SFact.Holds W) [Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false] := by
    simp only [AllHold,List.forall_mem_cons]
    exact ⟨hAEQ, hAFQ, hEHR, hHQS, hHRS, List.forall_mem_nil _⟩
  have ht0 : AllHold (SFact.Holds W) RpmppmStage0.Signs.holds0 := (root_signs S hc).append ha0
  have hs0 := RpmppmStage0.Signs.signs_hold S hc hb ht0
  have hb0 := RpmppmStage0.Coordinates.refined S hb hs0
  have ha1 : AllHold (SFact.Holds W) [Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false] := by
    simp only [AllHold,List.forall_mem_cons]
    exact ⟨hAEQ, hAFQ, hEHR, hHQS, hHRS, List.forall_mem_nil _⟩
  have ht1 : AllHold (SFact.Holds W) RpmppmStage1.Signs.holds0 := (root_signs S hc).append ha1
  have hs1 := RpmppmStage1.Signs.signs_hold S hc hb0 ht1
  exact RpmppmStage1.excluded S hb0 hs1

private theorem excluded_rpmppp (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) true))
    (hAFQ : SFact.Holds W (Bracket.fact (0,4,7) false))
    (hEHR : SFact.Holds W (Bracket.fact (3,5,8) true))
    (hHQS : SFact.Holds W (Bracket.fact (5,7,9) true))
    (hHRS : SFact.Holds W (Bracket.fact (5,8,9) true)) : False := by
  have ha0 : AllHold (SFact.Holds W) [Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true] := by
    simp only [AllHold,List.forall_mem_cons]
    exact ⟨hAEQ, hAFQ, hEHR, hHQS, hHRS, List.forall_mem_nil _⟩
  have ht0 : AllHold (SFact.Holds W) RpmpppStage0.Signs.holds0 := (root_signs S hc).append ha0
  have hs0 := RpmpppStage0.Signs.signs_hold S hc hb ht0
  exact RpmpppStage0.excluded S hb hs0

private theorem excluded_rpmpp (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) true))
    (hAFQ : SFact.Holds W (Bracket.fact (0,4,7) false))
    (hEHR : SFact.Holds W (Bracket.fact (3,5,8) true))
    (hHQS : SFact.Holds W (Bracket.fact (5,7,9) true)) : False := by
  rcases sign_cases S (5,8,9) (by decide) (by decide) (by decide) (by decide) with hHRS | hHRS
  · exact excluded_rpmppm S hc hb hAEQ hAFQ hEHR hHQS hHRS
  · exact excluded_rpmppp S hc hb hAEQ hAFQ hEHR hHQS hHRS

private theorem excluded_rpmp (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) true))
    (hAFQ : SFact.Holds W (Bracket.fact (0,4,7) false))
    (hEHR : SFact.Holds W (Bracket.fact (3,5,8) true)) : False := by
  rcases sign_cases S (5,7,9) (by decide) (by decide) (by decide) (by decide) with hHQS | hHQS
  · exact excluded_rpmpm S hc hb hAEQ hAFQ hEHR hHQS
  · exact excluded_rpmpp S hc hb hAEQ hAFQ hEHR hHQS

private theorem excluded_rpm (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) true))
    (hAFQ : SFact.Holds W (Bracket.fact (0,4,7) false)) : False := by
  rcases sign_cases S (3,5,8) (by decide) (by decide) (by decide) (by decide) with hEHR | hEHR
  · exact excluded_rpmm S hc hb hAEQ hAFQ hEHR
  · exact excluded_rpmp S hc hb hAEQ hAFQ hEHR

private theorem excluded_rpp (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) true))
    (hAFQ : SFact.Holds W (Bracket.fact (0,4,7) true)) : False := by
  have ha0 : AllHold (SFact.Holds W) [Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) true] := by
    simp only [AllHold,List.forall_mem_cons]
    exact ⟨hAEQ, hAFQ, List.forall_mem_nil _⟩
  have ht0 : AllHold (SFact.Holds W) RppStage0.Signs.holds0 := (root_signs S hc).append ha0
  have hs0 := RppStage0.Signs.signs_hold S hc ht0
  exact RppStage0.excluded S hb hs0

private theorem excluded_rp (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))] phys)
    (hAEQ : SFact.Holds W (Bracket.fact (0,3,7) true)) : False := by
  rcases sign_cases S (0,4,7) (by decide) (by decide) (by decide) (by decide) with hAFQ | hAFQ
  · exact excluded_rpm S hc hb hAEQ hAFQ
  · exact excluded_rpp S hc hb hAEQ hAFQ

private theorem excluded_r (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5)
    (hb : Box.Holds [((843510/7199441),(8033/8963)), ((930/8963),(6452372/8129441)), ((93/250),(814/907)), ((3720/8963),(907/1000)), ((1037/10000),(907/1000)), ((3720/8963),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((669548013/6355931000),(907/1000)), ((756038013/6452372000),(907/1000)), ((669548013/6355931000),(907/1000)), ((756038013/6452372000),(907/1000)), ((107601/226750),(1)), ((756038013/6452372000),(119149/157000))] phys) : False := by
  have ht0 : AllHold (SFact.Holds W) RStage0.Signs.holds0 := by
    simpa only [RStage0.Signs.holds0,List.append_nil] using root_signs S hc
  have hs0 := RStage0.Signs.signs_hold S hc ht0
  have hb0 := RStage0.Coordinates.refined S hb hs0
  have ht1 : AllHold (SFact.Holds W) RStage1.Signs.holds0 := by
    simpa only [RStage1.Signs.holds0,List.append_nil] using root_signs S hc
  have hs1 := RStage1.Signs.signs_hold S hc ht1
  have hb1 := RStage1.Coordinates.refined S hb0 hs1
  rcases sign_cases S (0,3,7) (by decide) (by decide) (by decide) (by decide) with hAEQ | hAEQ
  · exact excluded_rm S hc hb1 hAEQ
  · exact excluded_rp S hc hb1 hAEQ

theorem excluded (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) 0 5) : False :=
  excluded_r S hc S.coarse_box

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH
