module

public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Occupancy
public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Factors
public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.SharedFactors
public import Heilbronn.Ten.OneCorner.Pentagon.SpecialCosts

/-! The signed diagonal spread bound used by the cubic rows. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerBothSides

open Pentagon (QuadLabels spreadOrder orientedQuad spreadOK separate_sound labelsOK_sound quadConvex_sound
  quadInside_sound atLabels σ)
open TwoLowerSideTop (Endpoints coordinates physicalPoint unitCoordinates eval_bracket withSign)
open Nine.QuadrilateralHull (quadArea)
open Cover SignTrace Cert Expr

section
variable {h c d f : ℝ} {Y Z P Q R : Point} {m : Model}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z
local notation "s" => (93/1000 : ℝ)

theorem Core.spread_factor (S : Core h c d f Y Z P Q R m) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {bound : Endpoints}
    (hw : ∀ i, (bound i).1 < (bound i).2) {q : QuadLabels} {u v i j : ℕ} {sg : Bool}
    (hf : spreadOK tb q true u v i j (1457/250) = true) :
    0 ≤ (Factor.expr m bound (.spread q u v i j sg)).eval (unitCoordinates bound z) := by
  rcases hp : spreadOrder q true i j with ⟨a',b',c',d'⟩
  simp only [spreadOK,hp,Bool.and_eq_true,decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨hL,hq⟩,hu⟩,hv⟩,hAC⟩,hBD⟩,hij⟩,_⟩ := hf
  obtain ⟨hLt,hnd⟩ := labelsOK_sound hL
  have hQ := quadConvex_sound ht hq
  have hU := quadInside_sound ht hu
  have hV := quadInside_sound ht hv
  have hm := S.toLowerFrame.selection [a',b',c',d',u,v] (by simp) hLt hnd
  have he : atLabels V [a',b',c',d',u,v] = ![V a',V b',V c',V d',V u,V v] := by
    funext k
    fin_cases k <;> rfl
  rw [he] at hm
  have hspread := (QuadrilateralSpread.abs_diagonal_spread (by norm_num : 0 < s) hQ hU hV
    (separate_sound ht hBD) (separate_sound ht hAC) (by linarith only [hm])).1
  have area_eq : sarea (V q.1) (V q.2.1) (V q.2.2.1)+
      sarea (V q.1) (V q.2.2.1) (V q.2.2.2) =
      2*quadArea (V a') (V b') (V c') (V d') := by
    rcases q with ⟨a,b,c,d⟩
    by_cases he : (i = a ∧ j = c) ∨ (i = c ∧ j = a)
    all_goals
      simp [spreadOrder,orientedQuad,he] at hp
      obtain ⟨rfl,rfl,rfl,rfl⟩ := hp
      simp [quadArea,sarea]
      ring
  rcases q with ⟨a,b,c,d⟩
  simp only [Factor.expr,eval_plus,eval_minus,eval_k,Rat.cast_mul,eval_bracket _ _ hw,Bracket.eval]
  change sarea (V a) (V b) (V c)+sarea (V a) (V c) (V d) = _ at area_eq
  rw [area_eq]
  have hroot : (707/500 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  cases sg <;> norm_num [withSign,eval_bracket _ _ hw,Bracket.eval,σ] <;>
    rcases hij with ⟨hi,hj⟩ | ⟨hi,hj⟩ <;> rw [hi,hj]
  all_goals first
    | linarith only [hspread,hroot,le_abs_self (sarea (V d') (V u) (V v)-sarea (V b') (V u) (V v))]
    | linarith only [hspread,hroot,neg_le_abs (sarea (V d') (V u) (V v)-sarea (V b') (V u) (V v))]

end

end Heilbronn.Ten.OneCorner.TwoLowerBothSides
