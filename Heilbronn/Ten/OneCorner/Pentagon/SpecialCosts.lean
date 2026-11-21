module

public import Heilbronn.Ten.OneCorner.Pentagon.FactorGeometry
public import Heilbronn.Ten.Hulls.QuadrilateralSpread
public import Heilbronn.Ten.OneCorner.Pentagon.InitialSigns

/-! Endpoint drops and diagonal-spread costs in the exact-pentagon ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Cover SignTrace Cert.Expr
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

def dropShape (i : ℕ) (t : Bracket) : Bool :=
  decide ((i,t) ∈ ([(10,(0,1,8)),(11,(0,2,8)),(12,(0,1,9)),(13,(0,2,9))] : List (ℕ × Bracket)))

def dropSign (i : ℕ) : Bool := decide (i = 11 ∨ i = 13)

def dropOK (tb : List SFact) (i : ℕ) (t : Bracket) (ps : List ℕ) : Bool :=
  dropShape i t && areaTriangleOK tb t (dropSign i) ps

def separate (tb : List SFact) (a b u v : ℕ) : Bool :=
  (hasSign tb (a,b,u) true && hasSign tb (a,b,v) false) ||
    (hasSign tb (a,b,u) false && hasSign tb (a,b,v) true)

theorem separate_sound {w : ℕ → Point} {tb : List SFact} {a b u v : ℕ}
    (ht : AllHold (SFact.Holds w) tb) (h : separate tb a b u v = true) :
    sarea (w a) (w b) (w u) * sarea (w a) (w b) (w v) < 0 := by
  simp only [separate,Bool.and_eq_true,Bool.or_eq_true] at h
  rcases h with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · exact mul_neg_of_pos_of_neg (hasSign_sound ht hp) (hasSign_sound ht hq)
  · exact mul_neg_of_neg_of_pos (hasSign_sound ht hp) (hasSign_sound ht hq)

def orientedQuad : QuadLabels → Bool → QuadLabels
  | (a,b,c,d), true => (a,b,c,d)
  | (a,b,c,d), false => (a,d,c,b)

def spreadOrder (q : QuadLabels) (sg : Bool) (i j : ℕ) : QuadLabels :=
  let (a,b,c,d) := orientedQuad q sg
  if (i = a ∧ j = c) ∨ (i = c ∧ j = a) then (d,a,b,c) else (a,b,c,d)

def spreadOK (tb : List SFact) (q : QuadLabels) (orient : Bool) (u v i j : ℕ) (r : ℚ) : Bool :=
  let (a,b,c,d) := spreadOrder q orient i j
  labelsOK [a,b,c,d,u,v] && quadConvex tb (a,b,c,d) &&
    quadInside tb (a,b,c,d) u && quadInside tb (a,b,c,d) v &&
    separate tb a c u v && separate tb b d u v &&
    decide ((i = b ∧ j = d) ∨ (i = d ∧ j = b)) &&
    decide (r = 1457/250 ∨ (r = 6 ∧ q = (1,2,3,4) ∧ orient = true))

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "z" => coordinates h c d f X Y Z P Q
local notation "V" => physicalPoint z
local notation "s" => (93 / 1000 : ℝ)

theorem LowerCore.drop_checked (S : LowerCore h c d f X Y Z P Q) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {i : ℕ} {t : Bracket} {ps : List ℕ}
    (hf : dropOK tb i t ps = true) :
    0 ≤ (Factor.expr (.drop i t ps)).eval (unitCoordinates z) := by
  simp only [dropOK,Bool.and_eq_true] at hf
  have hcost := S.triangle_checked ht hf.2
  obtain ⟨hd,hdh,hh,hf',hfc,hc⟩ := S.anchors
  have hP := S.square 8
  have hQ := S.square 9
  change P ∈ unitSquare at hP
  change Q ∈ unitSquare at hQ
  have hsh := hf.1
  simp only [dropShape,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hsh
  rcases hsh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    norm_num [Factor.expr,dropSign,signedExpr,physicalPoint,coordinates,Bracket.eval,sarea] at hcost ⊢
  · nlinarith only [hcost,mul_nonneg hP.1 (sub_nonneg.mpr hh.le)]
  · nlinarith only [hcost,mul_nonneg hP.2.2.1 (sub_nonneg.mpr hc.le)]
  · nlinarith only [hcost,mul_nonneg hQ.1 (sub_nonneg.mpr hh.le)]
  · nlinarith only [hcost,mul_nonneg hQ.2.2.1 (sub_nonneg.mpr hc.le)]

private theorem spread_order_area (q : QuadLabels) (orient : Bool) (i j : ℕ) :
    let (a,b,c,d) := spreadOrder q orient i j
    (signedExpr orient (quadExpr q)).eval (unitCoordinates z) = 2*quadArea (V a) (V b) (V c) (V d) := by
  rcases q with ⟨a,b,c,d⟩
  by_cases he : (i = a ∧ j = c) ∨ (i = c ∧ j = a) <;>
    cases orient <;> simp [spreadOrder,orientedQuad,he,signedExpr,quadExpr,Bracket.eval,quadArea,sarea] <;> ring

/-- The absolute spread theorem gives either signed correction in the table. -/
theorem LowerCore.spread_checked (S : LowerCore h c d f X Y Z P Q) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {q : QuadLabels} {orient sg : Bool} {u v i j : ℕ} {r : ℚ}
    (hf : spreadOK tb q orient u v i j r = true) :
    0 ≤ (Factor.expr (.spread q orient u v i j sg r)).eval (unitCoordinates z) := by
  rcases hp : spreadOrder q orient i j with ⟨a',b',c',d'⟩
  simp only [spreadOK,hp,Bool.and_eq_true,decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨hL,hq⟩,hu⟩,hv⟩,hAC⟩,hBD⟩,hij⟩,hr⟩ := hf
  obtain ⟨hLt,hnd⟩ := labelsOK_sound hL
  have hQ := quadConvex_sound ht hq
  have hU := quadInside_sound ht hu
  have hV := quadInside_sound ht hv
  have hmin := S.selection [a',b',c',d',u,v] (by simp) hLt hnd
  have he : atLabels V [a',b',c',d',u,v] = ![V a',V b',V c',V d',V u,V v] := by
    funext k; fin_cases k <;> rfl
  rw [he] at hmin
  have hspread := QuadrilateralSpread.abs_diagonal_spread (by norm_num : 0 < s) hQ hU hV
    (separate_sound ht hBD) (separate_sound ht hAC) (by linarith only [hmin])
  dsimp only at hspread
  have hpos : 0 < 2*quadArea (V a') (V b') (V c') (V d') := mul_pos (by norm_num) hQ.quadArea_pos
  have hArea := spread_order_area (h := h) (c := c) (d := d) (f := f)
    (X := X) (Y := Y) (Z := Z) (P := P) (Q := Q) q orient i j
  rw [hp] at hArea
  dsimp only at hArea
  have hroot : (707/500 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hcost : (r : ℝ)*s + |sarea (V d') (V u) (V v)-sarea (V b') (V u) (V v)| ≤
      2*quadArea (V a') (V b') (V c') (V d') := by
    rcases hr with rfl | ⟨rfl,rfl,rfl⟩
    · norm_num
      linarith only [hspread.1,hroot]
    · have hW : 2*quadArea (V a') (V b') (V c') (V d') ≤ 1 := by
        rw [← hArea]
        have h := (central_quad S.anchors).2
        norm_num [signedExpr,quadExpr,Bracket.eval,physicalPoint,coordinates,quadArea]
        unfold quadArea at h
        linarith only [h]
      have hh : (1/11 : ℝ) ≤ s/(2*quadArea (V a') (V b') (V c') (V d')) :=
        (le_div_iff₀ hpos).2 (by linarith only [hW])
      have ha := hspread.2 hh
      norm_num at ha ⊢
      exact ha
  simp only [Factor.expr,eval_plus,eval_minus,eval_k,Rat.cast_mul]
  rw [hArea]
  cases sg <;> norm_num [signedExpr,Bracket.eval,σ] <;>
    rcases hij with ⟨hi,hj⟩ | ⟨hi,hj⟩ <;> rw [hi,hj]
  all_goals first
    | linarith only [hcost,le_abs_self (sarea (V d') (V u) (V v)-sarea (V b') (V u) (V v))]
    | linarith only [hcost,neg_le_abs (sarea (V d') (V u) (V v)-sarea (V b') (V u) (V v))]

theorem Core.drop_checked (S : Core h c d f X Y Z P Q) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {i : ℕ} {t : Bracket} {ps : List ℕ}
    (hf : dropOK tb i t ps = true) :
    0 ≤ (Factor.expr (.drop i t ps)).eval (unitCoordinates z) :=
  S.lowerCore.drop_checked ht hf

theorem Core.spread_checked (S : Core h c d f X Y Z P Q) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {q : QuadLabels} {orient sg : Bool} {u v i j : ℕ} {r : ℚ}
    (hf : spreadOK tb q orient u v i j r = true) :
    0 ≤ (Factor.expr (.spread q orient u v i j sg r)).eval (unitCoordinates z) :=
  S.lowerCore.spread_checked ht hf


end
end Heilbronn.Ten.OneCorner.Pentagon
