module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.Hulls.QuadrilateralSpread

/-! Read the two-diagonal spread inequality from a checked sign chart. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

open Cover SignTrace Nine.QuadrilateralHull
open OneCorner.Pentagon (areaQuadOK labelsOK_sound atLabels)
open OneCorner.LowerCentralSidePair (Domain quad_holds orientedPoint)

local notation "σ" => (93/1000 : ℝ)

theorem quad_diagonal_of_signs {W : ℕ → Point} (D : Domain W) {tb : List SFact}
    (hs : AllHold (SFact.Holds W) tb) (a b c d r t : ℕ) (e₁ e₂ : Bool)
    (hq : areaQuadOK tb (a,b,c,d) true [r,t] = true)
    (hdr : Bracket.read (b,d,r) tb = some e₁) (hdt : Bracket.read (b,d,t) tb = some (!e₁))
    (har : Bracket.read (a,c,r) tb = some e₂) (hat : Bracket.read (a,c,t) tb = some (!e₂)) :
    let area := sarea (W a) (W b) (W c)+sarea (W a) (W c) (W d)
    let gap := sgArea e₁ (sarea (W b) (W d) (W r))+sgArea (!e₁) (sarea (W b) (W d) (W t))
    (1457/250)*σ+gap ≤ area ∧ (area ≤ 11*σ → 6*σ+gap ≤ area) := by
  obtain ⟨hLabels, hconv, hin⟩ := quad_holds hs hq
  have hQ : ConvexQuad (W a) (W b) (W c) (W d) := by simpa [orientedPoint] using hconv
  have hr : InQuad (W r) (W a) (W b) (W c) (W d) := by simpa [orientedPoint] using hin r (by simp)
  have ht : InQuad (W t) (W a) (W b) (W c) (W d) := by simpa [orientedPoint] using hin t (by simp)
  obtain ⟨hb,hn⟩ := labelsOK_sound hLabels
  have hmin := D.selection [a,b,c,d,r,t] (by simp) hb hn
  have hvec : atLabels W [a,b,c,d,r,t] = ![W a,W b,W c,W d,W r,W t] := by
    funext i
    fin_cases i <;> rfl
  rw [hvec] at hmin
  have hR := Bracket.read_sound hs hdr
  have hT := Bracket.read_sound hs hdt
  have hAR := Bracket.read_sound hs har
  have hAT := Bracket.read_sound hs hat
  have hx : sarea (W b) (W d) (W r)*sarea (W b) (W d) (W t) < 0 := by
    cases e₁ <;> simp [OrientHolds,Bracket.eval] at hR hT
    · exact mul_neg_of_neg_of_pos hR hT
    · exact mul_neg_of_pos_of_neg hR hT
  have hy : sarea (W a) (W c) (W r)*sarea (W a) (W c) (W t) < 0 := by
    cases e₂ <;> simp [OrientHolds,Bracket.eval] at hAR hAT
    · exact mul_neg_of_neg_of_pos hAR hAT
    · exact mul_neg_of_pos_of_neg hAR hAT
  have hg : sarea (W d) (W r) (W t)-sarea (W b) (W r) (W t) =
      sarea (W b) (W d) (W r)-sarea (W b) (W d) (W t) := by unfold sarea; ring
  have hG : |sarea (W d) (W r) (W t)-sarea (W b) (W r) (W t)| =
      sgArea e₁ (sarea (W b) (W d) (W r))+sgArea (!e₁) (sarea (W b) (W d) (W t)) := by
    rw [hg]
    cases e₁ <;> simp [OrientHolds,Bracket.eval,sgArea] at hR hT ⊢
    · rw [abs_of_neg (sub_neg.mpr (hR.trans hT))]
      ring
    · rw [abs_of_pos (sub_pos.mpr (hT.trans hR))]
      ring
  have hp := QuadrilateralSpread.abs_diagonal_spread (s := σ) (by norm_num) hQ hr ht hx hy
    (by norm_num; exact hmin)
  dsimp only at hp
  rw [hG] at hp
  have hsqrt : (707/500 : ℝ) ≤ Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num) |>.le
  have hpositive : 0 < 2 * quadArea (W a) (W b) (W c) (W d) := by
    have hab := hQ.1
    have hcd := hQ.2.2.1
    unfold quadArea
    unfold sarea at hab hcd ⊢
    linarith only [hab,hcd]
  dsimp only
  constructor
  · unfold quadArea at hp
    nlinarith only [hp.1,hsqrt]
  · intro hc
    have hsp := hp.2 ((le_div_iff₀ hpositive).2 (by unfold quadArea; linarith only [hc]))
    unfold quadArea at hsp
    linarith only [hsp]

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
