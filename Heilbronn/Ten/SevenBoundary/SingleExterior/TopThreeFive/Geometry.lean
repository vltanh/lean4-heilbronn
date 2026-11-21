module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive.Box
public import Heilbronn.Ten.EightBoundary.Tables.Geometry
public import Heilbronn.Ten.OneCorner.Pentagon.SpecialCosts

/-! Geometric validation of every literal factor in the top-arc sums. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive

open Cover SignTrace Cert.Expr
open SameUpperCap (capHull)
open Nine.QuadrilateralHull (quadArea)
open EightBoundary (lineWord chord_change)
open OneCorner.Pentagon (hasSign hasSign_sound labelsOK labelsOK_sound triangleInside
  triangleInside_sound quadConvex quadConvex_sound quadInside quadInside_sound separate separate_sound)

local notation "s" => (93/1000 : ℝ)

def triangleOK (tb : List SFact) (t : Bracket) (ps : List ℕ) : Bool :=
  labelsOK (t.1::t.2.1::t.2.2::ps) && hasSign tb t true && ps.all (triangleInside tb t true)

def quadOK (tb : List SFact) (q : Quad) : Bool :=
  let (a,b,c,d) := q
  labelsOK [a,b,c,d,8,9] && quadConvex tb q && quadInside tb q 8 && quadInside tb q 9

def Factor.valid (extra : Bool) (tb : List SFact) : Factor → Bool
  | .tri (a,b,c) sg => labelsOK [a,b,c] && hasSign tb (a,b,c) sg
  | .triOne t r => triangleOK tb t [r]
  | .triTwo t => triangleOK tb t [8,9]
  | .quadBoth q => quadOK tb q
  | .spread (a,b,c,d) i j _ =>
    quadOK tb (a,b,c,d) && separate tb a c 8 9 && separate tb b d 8 9 &&
      decide ((i=a ∧ j=c) ∨ (i=b ∧ j=d))
  | .affine i => i != 39 || extra
  | .SUPK => extra
  | _ => true

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "z" => (coordinates a h b c d e f G O P)
local notation "W" => (realPoint z)
local notation "V" => (capHull a h b c d e f G)

private theorem clearance_list (S : Setting a h b c d e f G O P) (l : List ℕ)
    (hm : 3 ≤ l.length) (hl : labelsOK l = true) :
    93/2000 ≤ minTriangleArea (W ∘ l.get) := by
  obtain ⟨hL,hN⟩ := labelsOK_sound hl
  exact select_clearance S _ hm (fun i => hL _ (List.get_mem l i)) hN.injective_get

theorem tri_area (S : Setting a h b c d e f G O P) {tb : List SFact}
    (ht : AllHold (SFact.Holds W) tb) {i j k : ℕ} {sg : Bool}
    (hl : labelsOK [i,j,k] = true) (hs : hasSign tb (i,j,k) sg = true) :
    s ≤ sgArea sg (sarea (W i) (W j) (W k)) := by
  have he : W ∘ ([i,j,k] : List ℕ).get = ![W i,W j,W k] := by
    funext t
    fin_cases t <;> rfl
  have hm := clearance_list S [i,j,k] (by simp) hl
  rw [he] at hm
  have h := hasSign_sound ht hs
  change OrientHolds sg (sarea (W i) (W j) (W k)) at h
  rw [sgArea_eq_abs h]
  exact ThresholdCosts.triangle_zero hm

theorem tri_one_area (S : Setting a h b c d e f G O P) {tb : List SFact}
    (ht : AllHold (SFact.Holds W) tb) {i j k r : ℕ}
    (hl : triangleOK tb (i,j,k) [r] = true) :
    3*s ≤ sarea (W i) (W j) (W k) := by
  simp only [triangleOK,Bool.and_eq_true,List.all_cons,List.all_nil,Bool.and_true] at hl
  have he : W ∘ ([i,j,k,r] : List ℕ).get = ![W i,W j,W k,W r] := by
    funext t
    fin_cases t <;> rfl
  have hm := clearance_list S [i,j,k,r] (by simp) hl.1.1
  rw [he] at hm
  have hpos : 0 < sarea (W i) (W j) (W k) := hasSign_sound ht hl.1.2
  simpa only [abs_of_pos hpos] using ThresholdCosts.triangle_one (triangleInside_sound ht hl.2) hm

theorem tri_two_area (S : Setting a h b c d e f G O P) {tb : List SFact}
    (ht : AllHold (SFact.Holds W) tb) {i j k : ℕ}
    (hl : triangleOK tb (i,j,k) [8,9] = true) :
    (149/20)*s ≤ sarea (W i) (W j) (W k) := by
  simp only [triangleOK,Bool.and_eq_true,List.all_cons,List.all_nil,Bool.and_true] at hl
  have he : W ∘ ([i,j,k,8,9] : List ℕ).get = ![W i,W j,W k,W 8,W 9] := by
    funext t
    fin_cases t <;> rfl
  have hm := clearance_list S [i,j,k,8,9] (by simp) hl.1.1
  rw [he] at hm
  have hp : 0 < sarea (W i) (W j) (W k) := hasSign_sound ht hl.1.2
  have hB := ThresholdCosts.triangle_two (triangleInside_sound ht hl.2.1) (triangleInside_sound ht hl.2.2) hm
  rw [abs_of_pos hp] at hB
  linarith only [hB]

theorem quad_data (S : Setting a h b c d e f G O P) {tb : List SFact}
    (ht : AllHold (SFact.Holds W) tb) {i j k l : ℕ} (ho : quadOK tb (i,j,k,l) = true) :
    let A := W i
    let B := W j
    let C := W k
    let D := W l
    Nine.QuadrilateralHull.ConvexQuad A B C D ∧ Nine.QuadrilateralHull.InQuad (W 8) A B C D ∧
      Nine.QuadrilateralHull.InQuad (W 9) A B C D ∧
      93/2000 ≤ minTriangleArea ![A,B,C,D,W 8,W 9] := by
  simp only [quadOK,Bool.and_eq_true] at ho
  have he : W ∘ ([i,j,k,l,8,9] : List ℕ).get = ![W i,W j,W k,W l,W 8,W 9] := by
    funext t
    fin_cases t <;> rfl
  have hm := clearance_list S [i,j,k,l,8,9] (by simp) ho.1.1.1
  rw [he] at hm
  exact ⟨quadConvex_sound ht ho.1.1.2,quadInside_sound ht ho.1.2,quadInside_sound ht ho.2,hm⟩

theorem spread_area (S : Setting a h b c d e f G O P) {tb : List SFact}
    (ht : AllHold (SFact.Holds W) tb) {a b c d i j : ℕ}
    (hQ : quadOK tb (a,b,c,d) = true) (hAC : separate tb a c 8 9 = true)
    (hBD : separate tb b d 8 9 = true) (he : (i=a ∧ j=c) ∨ (i=b ∧ j=d)) :
    (29/5)*s+|sarea (W i) (W j) (W 8)-sarea (W i) (W j) (W 9)| ≤
      2*quadArea (W a) (W b) (W c) (W d) := by
  obtain ⟨hQ,hO,hP,hm⟩ := quad_data S ht hQ
  have ha := separate_sound ht hAC
  have hb := separate_sound ht hBD
  have hc := chord_change (W i) (W j) (W 8) (W 9)
  rw [sarea_cycle (W i) (W 8) (W 9),sarea_cycle (W j) (W 8) (W 9)] at hc
  rw [show sarea (W i) (W j) (W 8)-sarea (W i) (W j) (W 9) =
    sarea (W j) (W 8) (W 9)-sarea (W i) (W 8) (W 9) by linarith only [hc]]
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact EightBoundary.Tables.spread_ac hQ hO hP hb ha hm
  · exact EightBoundary.Tables.spread_bd hQ hO hP hb ha hm

private theorem affine_nonneg {extra : Bool} (S : Setting a h b c d e f G O P)
    (F : Placement a h b c d e f G O P) (hw : ∀ i, lineWord V O P i = arcWord 5 2 i)
    (hb : Box extra z) (hStrong : extra = true → InTriangle O (0,a) G (0,h))
    (i : Fin 40) (hi : i = 39 → extra = true) :
    0 ≤ (affine extra i.val).eval (unitCoordinates extra z) := by
  by_cases h₀ : i.val < 26
  · unfold affine
    dsimp only
    rw [ite_eq_left h₀]
    rcases em (i.val % 2 = 0) with h | h
    · simpa only [ite_eq_left h,eval_minus,eval_coord,eval_k] using sub_nonneg.mpr ((hb (i.val/2)).1)
    · simpa only [ite_eq_right h,eval_minus,eval_coord,eval_k] using sub_nonneg.mpr ((hb (i.val/2)).2)
  have hu : h ≤ (highH extra : ℝ) := by cases extra <;> exact (hb 7).2
  have h38 := scaled_gap S hu (sub_nonneg.mpr F.P_right.le) (m := 2) (abscissa_gap S hw)
  have h39 (he : extra = true) : 2*(lowX extra : ℝ) ≤ G.1-O.1 := by
    have hl := (strong_support S (hStrong he)).2.2.2
    have hpos := pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 2*s).trans_le hl)
      (sub_nonneg.mpr S.anchors.1.2.1.le)
    exact scaled_gap S hu hpos.le hl
  have hcommon (j : Fin 31) (hj : j ≠ 30) : 0 ≤ (Metric.affineExpr j.val).eval
      (Metric.unitCoordinates (Metric.physical a h b c d e f G)) :=
    Metric.affine_nonneg S j (fun e => (hj e).elim)
  rcases i with ⟨i,hiw⟩
  change ¬ i < 26 at h₀
  interval_cases i
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 18 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 19 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 20 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 21 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 22 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 23 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 24 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 25 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 26 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 27 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 28 (by decide)
  · simpa [affine,Metric.affineExpr,coordinates,Metric.physical,σ] using hcommon 29 (by decide)
  · norm_num [affine,coordinates]
    linarith only [h38]
  · norm_num [affine,coordinates,Metric.physical]
    have he := hi rfl
    linarith only [h39 he]

theorem factor_nonneg {extra : Bool} (S : Setting a h b c d e f G O P)
    (F : Placement a h b c d e f G O P) (hw : ∀ i, lineWord V O P i = arcWord 5 2 i)
    (hb : Box extra z) (hStrong : extra = true → InTriangle O (0,a) G (0,h))
    {tb : List SFact} (ht : AllHold (SFact.Holds W) tb) {v : Factor} (hv : v.valid extra tb = true) :
    0 ≤ (v.expr extra).eval (unitCoordinates extra z) := by
  obtain ⟨hL,hR,hT,_⟩ := S.ear_metrics
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := Metric.five_support_factors S
  cases v with
  | affine i =>
    apply affine_nonneg S F hw hb hStrong i
    intro he
    subst i
    simpa [Factor.valid] using hv
  | tri t sg =>
    rcases t with ⟨i,j,k⟩
    simp only [Factor.valid,Bool.and_eq_true] at hv
    have hl := tri_area S ht hv.1 hv.2
    cases sg <;> norm_num [Factor.expr,signed,Bracket.eval,sgArea,σ,Metric.σ] at hl ⊢ <;>
      linarith only [hl]
  | triOne t r =>
    rcases t with ⟨i,j,k⟩
    have hl := tri_one_area S ht hv
    norm_num [Factor.expr,Bracket.eval,σ,Metric.σ]
    linarith only [hl]
  | triTwo t =>
    rcases t with ⟨i,j,k⟩
    have hl := tri_two_area S ht hv
    norm_num [Factor.expr,Bracket.eval,K,σ,Metric.σ]
    linarith only [hl]
  | quadBoth q =>
    rcases q with ⟨i,j,k,l⟩
    obtain ⟨hq,hO,hP,hm⟩ := quad_data S ht hv
    have ha := ThresholdCosts.quad_two hq hO hP hm
    norm_num [Factor.expr,σ,Metric.σ]
    linarith only [ha]
  | spread q i j sg =>
    rcases q with ⟨a,b,c,d⟩
    simp only [Factor.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    have hl := spread_area S ht hv.1.1.1 hv.1.1.2 hv.1.2 hv.2
    let Δ := sarea (W i) (W j) (W 8)-sarea (W i) (W j) (W 9)
    cases sg <;> norm_num [Factor.expr,signed,Bracket.eval,σ,Metric.σ]
    · linarith only [hl, neg_le_abs Δ]
    · linarith only [hl, le_abs_self Δ]
  | EP => norm_num [Factor.expr,coordinates,Metric.physical,σ,Metric.σ]; linarith only [hT]
  | EL => norm_num [Factor.expr,coordinates,Metric.physical,σ,Metric.σ]; linarith only [hL]
  | ER => norm_num [Factor.expr,coordinates,Metric.physical,σ,Metric.σ]; linarith only [hR]
  | SUPK =>
    have h := (strong_support S (hStrong hv)).2.1
    norm_num [Factor.expr,coordinates,Metric.physical,K,σ,Metric.σ]
    linarith only [h]
  | AHGFE => norm_num [Factor.expr,coordinates,Metric.physical,σ,Metric.σ]; linarith only [h₁]
  | BCDEF => norm_num [Factor.expr,coordinates,Metric.physical,σ,Metric.σ]; linarith only [h₂]
  | DEFGH => norm_num [Factor.expr,coordinates,Metric.physical,σ,Metric.σ]; linarith only [h₃]
  | HABCD => norm_num [Factor.expr,coordinates,Metric.physical,σ,Metric.σ]; linarith only [h₄]
  | ABCDE => norm_num [Factor.expr,coordinates,Metric.physical,σ,Metric.σ]; linarith only [h₅]
  | UABCD =>
    have h := Metric.bottom_area_lt S
    norm_num [Factor.expr,realPoint,coordinates,Metric.physical,capHull,σ,Metric.σ] at h ⊢
    linarith only [h]
  | UEFGH =>
    have h := S.top_cap_area
    norm_num [Factor.expr,realPoint,coordinates,Metric.physical,capHull,σ,Metric.σ] at h ⊢
    linarith only [h]
  | UBR => norm_num [Factor.expr,coordinates,Metric.physical,σ,Metric.σ]; linarith only [Metric.bottom_right_area_lt S]
  | UAEF =>
    have h := (aef_bef_area S).1
    norm_num [Factor.expr,Bracket.eval,realPoint,coordinates,Metric.physical,capHull] at h ⊢
    linarith only [h]
  | UBEF =>
    have h := (aef_bef_area S).2
    norm_num [Factor.expr,Bracket.eval,realPoint,coordinates,Metric.physical,capHull] at h ⊢
    linarith only [h]

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive
