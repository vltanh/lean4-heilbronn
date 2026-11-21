module

public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.BoundFactors
public import Heilbronn.Ten.OneCorner.Pentagon.SpecialCosts

/-! Support and diagonal spread inequalities used in the physical certificates. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairThreeCaps

open Cert Expr SignTrace Cover
open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (Endpoint valid areaVars areaIndex recordAt Relation supportRate
  PentagonLabels polygon5OK)
open Pentagon (QuadLabels labelsOK labelsOK_sound atLabels areaQuadOK areaTriangleOK
  quadConvex_sound quadInside_sound hasSign hasSign_sound spreadOrder spreadOK orientedQuad separate_sound)
open Nine.QuadrilateralHull (ConvexQuad quadArea)

def capProduct (rs : Array Endpoint) (ref : UpperReference)
    (X Y : Bracket) (sg axis : Bool) : Expr :=
  ref.expr rs * signedExpr (if axis then X else Y) sg

def capped (X Y : Bracket) (axis : Bool) : Bracket := if axis then Y else X

def pentagonExpr (rs : Array Endpoint) (p : PentagonLabels) (sg axis : Bool) (ref : UpperReference) : Expr :=
  let (a,b,_,d,e) := p
  capProduct rs ref (a,b,e) (a,d,e) sg axis - k (11*(93/1000))*(signedExpr (a,b,e) sg-signedExpr (a,b,d) sg)

def pentagonOK (tb : List SFact) (rs : Array Endpoint) (p : PentagonLabels)
    (sg axis : Bool) (ref : UpperReference) : Bool :=
  let (a,b,c,d,e) := p
  labelsOK [a,b,c,d,e] && polygon5OK tb p sg &&
    ref.check tb rs (capped (a,b,e) (a,d,e) axis) sg

def quadRate (i : Fin 3) : ℚ :=
  if i = 0 then 29/5 else if i = 1 then 149/20 else 139/10

def quadSupportExpr (rs : Array Endpoint) (q : QuadLabels) (axis : Bool) (ref : UpperReference)
    (i : Fin 3) : Expr :=
  let (a,b,c,d) := q
  capProduct rs ref (a,b,c) (a,b,d) true axis -
    k (quadRate i*(93/1000))*(signedExpr (a,b,d) true-signedExpr (a,c,d) true)

def quadSupportOK (tb : List SFact) (rs : Array Endpoint) (q : QuadLabels) (axis : Bool)
    (ref : UpperReference) (ps : List ℕ) (i : Fin 3) : Bool :=
  let (a,b,c,d) := q
  areaQuadOK tb q true ps &&
    ref.check tb rs (capped (a,b,c) (a,b,d) axis) true &&
    (if i = 0 then decide (ps.length = 1)
      else decide (ps.length = i.val) && areaTriangleOK tb (a,c,d) true ps &&
        areaTriangleOK tb (b,c,d) true [])

def quadAreaExpr (rs : Array Endpoint) (q : QuadLabels) (axis : Bool)
    (ref : UpperReference) (ps : List ℕ) (lx ly lz lv : ℕ) : Expr :=
  let (a,b,c,d) := q
  let X := (recordAt rs lx).value
  let Y := (recordAt rs ly).value
  let Z := (recordAt rs lz).value
  let V := (recordAt rs lv).value
  let cost := max (Pentagon.quadCost ps.length) (max (X+Z) (Y+V))
  capProduct rs ref (a,b,c) (a,b,d) true axis -
    k cost * (signedExpr (a,b,d) true-signedExpr (a,c,d) true) - k (min (X*Y) (Z*V))

def lowOK (tb : List SFact) (rs : Array Endpoint) (t : Bracket) (i : ℕ) : Bool :=
  endpointOK tb t true (recordAt rs i) && (recordAt rs i).lower && decide (0 ≤ (recordAt rs i).value)

def quadAreaOK (tb : List SFact) (rs : Array Endpoint) (q : QuadLabels) (axis : Bool)
    (ref : UpperReference) (ps : List ℕ) (lx ly lz lv : ℕ) : Bool :=
  let (a,b,c,d) := q
  areaQuadOK tb q true ps && ref.check tb rs (capped (a,b,c) (a,b,d) axis) true &&
    lowOK tb rs (a,b,c) lx && lowOK tb rs (a,b,d) ly && lowOK tb rs (a,c,d) lz &&
    lowOK tb rs (b,c,d) lv

def spreadExpr (q : QuadLabels) (u w i j : ℕ) (sg : Bool) (r : ℚ) : Expr :=
  let (a,b,c,d) := q
  signedExpr (a,b,c) true + signedExpr (a,c,d) true - k (r*(93/1000)) +
    (if sg then signedExpr (j,u,w) true-signedExpr (i,u,w) true else signedExpr (i,u,w) true-signedExpr (j,u,w) true)

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z
local notation "A" => areaVars V
local notation "σ₀" => (93/1000 : ℝ)

private theorem signed_nonneg {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {t : Bracket} {sg : Bool} (hs : hasSign tb t sg = true) :
    0 ≤ (signedExpr t sg).eval z := by
  rw [signedExpr_eval,sgArea_eq_abs (hasSign_sound ht hs)]
  exact abs_nonneg _

theorem Core.capProduct_le (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {rs : Array Endpoint} (hr : RecordsHold A rs)
    {ref : UpperReference} {X Y : Bracket} {sg axis : Bool}
    (hx : 0 ≤ (signedExpr X sg).eval z) (hy : 0 ≤ (signedExpr Y sg).eval z)
    (hc : ref.check tb rs (capped X Y axis) sg = true) :
    (signedExpr X sg).eval z * (signedExpr Y sg).eval z ≤ (capProduct rs ref X Y sg axis).eval z := by
  cases axis
  · simp only [capped,Bool.false_eq_true,ite_false] at hc
    simp only [capProduct,Bool.false_eq_true,ite_false,eval_times]
    exact mul_le_mul_of_nonneg_right (S.upper_ref ht hr hc) hy
  · simp only [capped,ite_true] at hc
    simp only [capProduct,ite_true,eval_times]
    rw [mul_comm ((signedExpr X sg).eval z)]
    exact mul_le_mul_of_nonneg_right (S.upper_ref ht hr hc) hx

theorem Core.pentagon_nonneg (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {rs : Array Endpoint} (hr : RecordsHold A rs)
    {p : PentagonLabels} {sg axis : Bool} {ref : UpperReference} (hc : pentagonOK tb rs p sg axis ref = true) :
    0 ≤ (pentagonExpr rs p sg axis ref).eval z := by
  obtain ⟨a,b,c,d,e⟩ := p
  simp only [pentagonOK,Bool.and_eq_true] at hc
  have hp := S.domain.pentagon_support ht hc.1.1 hc.1.2
  have hsg := hc.1.2
  simp only [polygon5OK,List.all_eq_true] at hsg
  have hprod := S.capProduct_le ht hr
    (signed_nonneg ht (hsg (a,b,e) (by simp))) (signed_nonneg ht (hsg (a,d,e) (by simp))) hc.2
  simp only [signedExpr_eval,Bracket.eval] at hprod
  simp only [pentagonExpr,eval_minus,eval_times,eval_k,signedExpr_eval,Bracket.eval,Rat.cast_mul]
  norm_num at hp ⊢
  linarith only [hp,hprod]

private theorem signed_quad_pos {a b c d : ℕ} (hq : ConvexQuad (V a) (V b) (V c) (V d)) :
    0 ≤ (signedExpr (a,b,c) true).eval z ∧ 0 ≤ (signedExpr (a,b,d) true).eval z := by
  have h : 0 ≤ sarea (V a) (V b) (V d) := by
    rw [sarea_cycle]
    exact hq.2.2.2.le
  simpa [signedExpr_eval,Bracket.eval,sgArea] using And.intro hq.1.le h

theorem Core.quadSupport_nonneg (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {rs : Array Endpoint} (hr : RecordsHold A rs)
    {q : QuadLabels} {axis : Bool} {ref : UpperReference} {ps : List ℕ} {i : Fin 3}
    (hc : quadSupportOK tb rs q axis ref ps i = true) :
    0 ≤ (quadSupportExpr rs q axis ref i).eval z := by
  obtain ⟨a,b,c,d⟩ := q
  simp only [quadSupportOK,Bool.and_eq_true] at hc
  have hq := hc.1.1
  have hq' := hq
  simp only [areaQuadOK,ite_true,Bool.and_eq_true] at hq'
  have hQ := quadConvex_sound ht hq'.1.2
  obtain ⟨hx,hy⟩ := signed_quad_pos hQ
  have hp := S.capProduct_le ht hr hx hy hc.1.2
  simp only [signedExpr_eval,Bracket.eval,sgArea,ite_true] at hp hx hy
  have hsum : sarea (V a) (V b) (V c) + sarea (V a) (V c) (V d) =
      sarea (V a) (V b) (V d) + sarea (V b) (V c) (V d) := by
    unfold sarea
    ring
  simp only [quadSupportExpr,eval_minus,eval_times,eval_k,signedExpr_eval,Bracket.eval,sgArea,ite_true,Rat.cast_mul]
  fin_cases i
  · have hrel : (Relation.supportQuad (a,b,c,d) ps true 0).premise tb = true := by
      simpa [Relation.premise,hq] using hc.2
    have hm := S.domain.quad_support ht hrel
    norm_num [supportRate,quadRate,sgArea] at hm ⊢
    linarith only [hm,hp]
  all_goals
    norm_num [Fin.ext_iff] at hc
    have hz := S.domain.triangle_checked ht hc.2.1.2
    have hw := S.domain.triangle_checked ht hc.2.2
    simp only [Bracket.eval,sgArea,ite_true,List.length_nil] at hz hw
    rw [hc.2.1.1] at hz
    norm_num [Pentagon.triangleCost,Pentagon.σ,quadRate] at hz hw ⊢
  · have hm := QuadrilateralSupport.one_opposite_support (s := σ₀) (by norm_num) hQ
      (Or.inl ⟨by linarith only [hz],by linarith only [hw]⟩)
    norm_num at hm
    linarith only [hm,hp]
  · let Δ := sarea (V a) (V b) (V d) - sarea (V a) (V c) (V d)
    rcases le_or_gt Δ 0 with hd | hd
    · have he := mul_nonneg hx hy
      dsimp [Δ] at hd
      nlinarith only [he,hd,hp]
    · have hX : σ₀+Δ ≤ sarea (V a) (V b) (V c) := by dsimp [Δ]; linarith only [hw,hsum]
      have hY : (347/500 : ℝ)+Δ ≤ sarea (V a) (V b) (V d) := by dsimp [Δ]; linarith only [hz]
      have hprod := mul_le_mul hX hY (by linarith only [hd] : 0 ≤ (347/500 : ℝ)+Δ) hx
      dsimp [Δ] at hprod
      have hsq := sq_nonneg (2*Δ-((139/10)*σ₀-347/500-σ₀))
      dsimp [Δ] at hsq
      nlinarith only [hprod,hp,hsq]

private theorem Core.lower_ref (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {rs : Array Endpoint} (hr : RecordsHold A rs)
    {t : Bracket} {i : ℕ} (hc : lowOK tb rs t i = true) :
    0 ≤ ((recordAt rs i).value : ℝ) ∧ ((recordAt rs i).value : ℝ) ≤ (signedExpr t true).eval z := by
  simp only [lowOK,Bool.and_eq_true,decide_eq_true_eq] at hc
  refine ⟨by exact_mod_cast hc.2,?_⟩
  simpa only [hc.1.2,ite_true] using endpoint_cast ht (record_sound (S.domain.area_vars 0).1 hr i) hc.1.1

theorem Core.quadArea_nonneg (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {rs : Array Endpoint} (hr : RecordsHold A rs)
    {q : QuadLabels} {axis : Bool} {ref : UpperReference} {ps : List ℕ} {lx ly lz lv : ℕ}
    (hc : quadAreaOK tb rs q axis ref ps lx ly lz lv = true) :
    0 ≤ (quadAreaExpr rs q axis ref ps lx ly lz lv).eval z := by
  obtain ⟨a,b,c,d⟩ := q
  simp only [quadAreaOK,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hq,hcap⟩,hax⟩,hay⟩,haz⟩,hav⟩ := hc
  obtain ⟨hLX,hX⟩ := S.lower_ref ht hr hax
  obtain ⟨hLY,hY⟩ := S.lower_ref ht hr hay
  obtain ⟨hLZ,hZ⟩ := S.lower_ref ht hr haz
  obtain ⟨hLV,hV⟩ := S.lower_ref ht hr hav
  have hprod := S.capProduct_le ht hr (hLX.trans hX) (hLY.trans hY) hcap
  let X := sarea (V a) (V b) (V c)
  let Y := sarea (V a) (V b) (V d)
  let Z := sarea (V a) (V c) (V d)
  let W := sarea (V b) (V c) (V d)
  let Lx : ℝ := (recordAt rs lx).value
  let Ly : ℝ := (recordAt rs ly).value
  let Lz : ℝ := (recordAt rs lz).value
  let Lv : ℝ := (recordAt rs lv).value
  simp only [signedExpr_eval,Bracket.eval,sgArea,ite_true] at hX hY hZ hV hprod
  change Lx ≤ X at hX
  change Ly ≤ Y at hY
  change Lz ≤ Z at hZ
  change Lv ≤ W at hV
  change X*Y ≤ (capProduct rs ref (a,b,c) (a,b,d) true axis).eval z at hprod
  have hs : X+Z = Y+W := by
    dsimp [X,Y,Z,W,sarea]
    ring
  let cost := max (Pentagon.quadCost ps.length : ℝ) (max (Lx+Lz) (Ly+Lv))
  let floor := min (Lx*Ly) (Lz*Lv)
  have hg : (Pentagon.quadCost ps.length : ℝ) ≤ X+Z := by
    have h := S.domain.quad_checked ht hq
    unfold quadArea at h
    dsimp [X,Z]
    linarith only [h]
  have hcost : cost ≤ X+Z := by
    refine max_le hg (max_le (add_le_add hX hZ) ?_)
    rw [hs]
    exact add_le_add hY hV
  have hnon : 0 ≤ cost := (add_nonneg hLX hLZ).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  have hxy : floor ≤ X*Y := (min_le_left _ _).trans (mul_le_mul hX hY hLY (hLX.trans hX))
  have hzw : floor ≤ Z*W := (min_le_right _ _).trans (mul_le_mul hZ hV hLV (hLZ.trans hZ))
  have hid : X*Y = (X+Z)*(Y-Z)+Z*W := by
    nlinarith only [congrArg (fun t : ℝ => t*Z) hs]
  simp only [quadAreaExpr,eval_minus,eval_times,eval_k,Rat.cast_max,Rat.cast_min,Rat.cast_mul,Rat.cast_add,
    signedExpr_eval,Bracket.eval,sgArea,ite_true]
  change 0 ≤ (capProduct rs ref (a,b,c) (a,b,d) true axis).eval z-cost*(Y-Z)-floor
  rcases le_or_gt (Y-Z) 0 with hd | hd
  · linarith only [hxy,hprod,mul_nonpos_of_nonneg_of_nonpos hnon hd]
  · linarith only [hzw,hprod,hid,mul_le_mul_of_nonneg_right hcost hd.le]

private theorem spread_order_area (q : QuadLabels) (i j : ℕ) :
    let (a,b,c,d) := spreadOrder q true i j
    (signedExpr (q.1,q.2.1,q.2.2.1) true + signedExpr (q.1,q.2.2.1,q.2.2.2) true).eval z =
      2*quadArea (V a) (V b) (V c) (V d) := by
  rcases q with ⟨a,b,c,d⟩
  by_cases he : (i = a ∧ j = c) ∨ (i = c ∧ j = a) <;>
    simp [spreadOrder,orientedQuad,he,signedExpr_eval,Bracket.eval,sgArea,quadArea,sarea] <;> ring

/-- The diagonal spread bound uses only the actual contact anchors and
the minimum of the selected six labels.  It applies across C1 occupancies. -/
theorem domain_spread_nonneg (ha : C1Anchors h c d f) (dom : LowerCentralSidePair.Domain V) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {q : QuadLabels} {sg : Bool} {u w i j : ℕ} {r : ℚ}
    (hf : spreadOK tb q true u w i j r = true) :
    0 ≤ (spreadExpr q u w i j sg r).eval z := by
  rcases hp : spreadOrder q true i j with ⟨a',b',c',d'⟩
  simp only [spreadOK,hp,Bool.and_eq_true,decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨hL,hq⟩,hu⟩,hw⟩,hAC⟩,hBD⟩,hij⟩,hr⟩ := hf
  obtain ⟨hLt,hnd⟩ := labelsOK_sound hL
  have hQ := quadConvex_sound ht hq
  have hU := quadInside_sound ht hu
  have hW := quadInside_sound ht hw
  have hmin := dom.selection [a',b',c',d',u,w] (by simp) hLt hnd
  have he : atLabels V [a',b',c',d',u,w] = ![V a',V b',V c',V d',V u,V w] := by
    funext k; fin_cases k <;> rfl
  rw [he] at hmin
  have hspread := QuadrilateralSpread.abs_diagonal_spread (by norm_num : 0 < σ₀) hQ hU hW
    (separate_sound ht hBD) (separate_sound ht hAC) (by linarith only [hmin])
  dsimp only at hspread
  have hpos : 0 < 2*quadArea (V a') (V b') (V c') (V d') := mul_pos (by norm_num) hQ.quadArea_pos
  have hArea := spread_order_area (h := h) (c := c) (d := d) (f := f)
    (Y := Y) (Z := Z) (P := P) (Q := Q) (R := R) q i j
  rw [hp] at hArea
  dsimp only at hArea
  have hroot : (707/500 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hcost : (r : ℝ)*σ₀ + |sarea (V d') (V u) (V w)-sarea (V b') (V u) (V w)| ≤
      2*quadArea (V a') (V b') (V c') (V d') := by
    rcases hr with rfl | ⟨rfl,rfl,_⟩
    · norm_num
      linarith only [hspread.1,hroot]
    · have hW : 2*quadArea (V a') (V b') (V c') (V d') ≤ 1 := by
        rw [← hArea]
        norm_num [signedExpr_eval,Bracket.eval,physicalPoint,coordinates,sgArea,sarea]
        nlinarith only [mul_nonneg (sub_nonneg.mpr ha.2.1) (sub_nonneg.mpr ha.2.2.2.2.1)]
      have hh : (1/11 : ℝ) ≤ σ₀/(2*quadArea (V a') (V b') (V c') (V d')) :=
        (le_div_iff₀ hpos).2 (by linarith only [hW])
      have ha := hspread.2 hh
      norm_num at ha ⊢
      exact ha
  rcases q with ⟨a,b,c,d⟩
  simp only [spreadExpr,eval_plus,eval_minus,eval_k,Rat.cast_mul,eval_times] at hArea ⊢
  rw [hArea]
  cases sg <;> norm_num [signedExpr_eval,Bracket.eval,sgArea] <;>
    rcases hij with ⟨hi,hj⟩ | ⟨hi,hj⟩ <;> rw [hi,hj]
  all_goals first
    | linarith only [hcost,le_abs_self (sarea (V d') (V u) (V w)-sarea (V b') (V u) (V w))]
    | linarith only [hcost,neg_le_abs (sarea (V d') (V u) (V w)-sarea (V b') (V u) (V w))]


theorem Core.spread_nonneg (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {q : QuadLabels} {sg : Bool} {u w i j : ℕ} {r : ℚ}
    (hf : spreadOK tb q true u w i j r = true) :
    0 ≤ (spreadExpr q u w i j sg r).eval z :=
  domain_spread_nonneg S.anchors S.domain ht hf

end

end Heilbronn.Ten.OneCorner.CentralPairThreeCaps
