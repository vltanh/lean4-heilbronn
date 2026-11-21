module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.FactorCaps
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.SupportRates
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.SupportFactors

/-! Pentagonal and quadrilateral support factors with actual ear and area witnesses. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralBothSides

open Cover SignTrace Cert Expr IntervalCertificate
open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (Endpoint areaVars recordAt Relation supportRate polygon5OK PentagonLabels)
open CentralPairThreeCaps (RecordsHold record_sound signedExpr signedExpr_eval endpoint_cast lowOK capped)
open Pentagon (QuadLabels labelsOK areaQuadOK areaTriangleOK triangleCost hasSign hasSign_sound quadConvex_sound)
open Nine.QuadrilateralHull (ConvexQuad quadArea)
local notation "σ₀" => (93/1000 : ℝ)

def capProduct (b : Box) (rs : Array Endpoint) (ref : CapRef)
    (X Y : Bracket) (sg axis : Bool) : Expr :=
  ref.expr b rs * signedExpr (if axis then X else Y) sg

def pentagonExpr (box : Box) (rs : Array Endpoint) (p : PentagonLabels) (sg axis : Bool) (ref : CapRef) : Expr :=
  let (a,b,_,d,e) := p
  capProduct box rs ref (a,b,e) (a,d,e) sg axis - k (11*(93/1000))*(signedExpr (a,b,e) sg-signedExpr (a,b,d) sg)

def pentagonOK (tb : List SFact) (rs : Array Endpoint) (p : PentagonLabels)
    (sg axis : Bool) (ref : CapRef) : Bool :=
  let (a,b,c,d,e) := p
  labelsOK [a,b,c,d,e] && polygon5OK tb p sg &&
    ref.check tb rs (capped (a,b,e) (a,d,e) axis) sg

def quadAreaExpr (box : Box) (rs : Array Endpoint) (q : QuadLabels) (axis : Bool)
    (ref : CapRef) (ps : List ℕ) (lx ly lz lv : ℕ) : Expr :=
  let (a,b,c,d) := q
  let X := (recordAt rs lx).value
  let Y := (recordAt rs ly).value
  let Z := (recordAt rs lz).value
  let V := (recordAt rs lv).value
  let cost := max (Pentagon.quadCost ps.length) (max (X+Z) (Y+V))
  capProduct box rs ref (a,b,c) (a,b,d) true axis -
    k cost * (signedExpr (a,b,d) true-signedExpr (a,c,d) true) - k (min (X*Y) (Z*V))

def quadAreaOK (tb : List SFact) (rs : Array Endpoint) (q : QuadLabels) (axis : Bool)
    (ref : CapRef) (ps : List ℕ) (lx ly lz lv : ℕ) : Bool :=
  let (a,b,c,d) := q
  areaQuadOK tb q true ps && ref.check tb rs (capped (a,b,c) (a,b,d) axis) true &&
    lowOK tb rs (a,b,c) lx && lowOK tb rs (a,b,d) ly && lowOK tb rs (a,c,d) lz &&
    lowOK tb rs (b,c,d) lv


def quadSupportExpr (b : Box) (rs : Array Endpoint) (q : QuadLabels) (axis : Bool) (ref : CapRef)
    (rate : QuadRate) : Expr :=
  let (a,b',c,d) := q
  capProduct b rs ref (a,b',c) (a,b',d) true axis -
    k (rate.value*(93/1000))*(signedExpr (a,b',d) true-signedExpr (a,c,d) true)

def quadSupportOK (tb : List SFact) (rs : Array Endpoint) (q : QuadLabels) (axis : Bool)
    (ref : CapRef) (ps : List ℕ) (rate : QuadRate) : Bool :=
  let (a,b,c,d) := q
  areaQuadOK tb q true ps && ref.check tb rs (capped (a,b,c) (a,b,d) axis) true && rate.check tb q ps true


section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z
local notation "A" => areaVars V

private theorem signed_nonneg {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {t : Bracket} {sg : Bool} (hs : hasSign tb t sg = true) :
    0 ≤ (signedExpr t sg).eval z := by
  rw [signedExpr_eval,sgArea_eq_abs (hasSign_sound ht hs)]
  exact abs_nonneg _

theorem Core.capProduct_le (S : Core h c d f Y Z P Q R) {b : Box} (hb : b.Holds z) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {rs : Array Endpoint} (hr : RecordsHold A rs)
    {ref : CapRef} {X Y : Bracket} {sg axis : Bool}
    (hx : 0 ≤ (signedExpr X sg).eval z) (hy : 0 ≤ (signedExpr Y sg).eval z)
    (hc : ref.check tb rs (capped X Y axis) sg = true) :
    (signedExpr X sg).eval z * (signedExpr Y sg).eval z ≤ (capProduct b rs ref X Y sg axis).eval z := by
  cases axis
  · simp only [capped,Bool.false_eq_true,ite_false] at hc
    simp only [capProduct,Bool.false_eq_true,ite_false,eval_times]
    exact mul_le_mul_of_nonneg_right (S.upper_ref hb ht hr hc) hy
  · simp only [capped,ite_true] at hc
    simp only [capProduct,ite_true,eval_times]
    rw [mul_comm ((signedExpr X sg).eval z)]
    exact mul_le_mul_of_nonneg_right (S.upper_ref hb ht hr hc) hx

theorem Core.pentagon_nonneg (S : Core h c d f Y Z P Q R) {b : Box} (hb : b.Holds z) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {rs : Array Endpoint} (hr : RecordsHold A rs)
    {p : PentagonLabels} {sg axis : Bool} {ref : CapRef} (hc : pentagonOK tb rs p sg axis ref = true) :
    0 ≤ (pentagonExpr b rs p sg axis ref).eval z := by
  obtain ⟨a,b,c,d,e⟩ := p
  simp only [pentagonOK,Bool.and_eq_true] at hc
  have hp := S.domain.pentagon_support ht hc.1.1 hc.1.2
  have hsg := hc.1.2
  simp only [polygon5OK,List.all_eq_true] at hsg
  have hprod := S.capProduct_le hb ht hr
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

private theorem Core.lower_ref (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {rs : Array Endpoint} (hr : RecordsHold A rs)
    {t : Bracket} {i : ℕ} (hc : lowOK tb rs t i = true) :
    0 ≤ ((recordAt rs i).value : ℝ) ∧ ((recordAt rs i).value : ℝ) ≤ (signedExpr t true).eval z := by
  simp only [lowOK,Bool.and_eq_true,decide_eq_true_eq] at hc
  refine ⟨by exact_mod_cast hc.2,?_⟩
  simpa only [hc.1.2,ite_true] using endpoint_cast ht (record_sound (S.domain.area_vars 0).1 hr i) hc.1.1

theorem Core.quadArea_nonneg (S : Core h c d f Y Z P Q R) {box : Box} (hb : box.Holds z) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {rs : Array Endpoint} (hr : RecordsHold A rs)
    {q : QuadLabels} {axis : Bool} {ref : CapRef} {ps : List ℕ} {lx ly lz lv : ℕ}
    (hc : quadAreaOK tb rs q axis ref ps lx ly lz lv = true) :
    0 ≤ (quadAreaExpr box rs q axis ref ps lx ly lz lv).eval z := by
  obtain ⟨a,b,c,d⟩ := q
  simp only [quadAreaOK,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hq,hcap⟩,hax⟩,hay⟩,haz⟩,hav⟩ := hc
  obtain ⟨hLX,hX⟩ := S.lower_ref ht hr hax
  obtain ⟨hLY,hY⟩ := S.lower_ref ht hr hay
  obtain ⟨hLZ,hZ⟩ := S.lower_ref ht hr haz
  obtain ⟨hLV,hV⟩ := S.lower_ref ht hr hav
  have hprod := S.capProduct_le hb ht hr (hLX.trans hX) (hLY.trans hY) hcap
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
  change X*Y ≤ (capProduct box rs ref (a,b,c) (a,b,d) true axis).eval z at hprod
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
  change 0 ≤ (capProduct box rs ref (a,b,c) (a,b,d) true axis).eval z-cost*(Y-Z)-floor
  rcases le_or_gt (Y-Z) 0 with hd | hd
  · linarith only [hxy,hprod,mul_nonpos_of_nonneg_of_nonpos hnon hd]
  · linarith only [hzw,hprod,hid,mul_le_mul_of_nonneg_right hcost hd.le]


theorem Core.quadSupport_nonneg (S : Core h c d f Y Z P Q R) {b : Box} (hb : b.Holds z) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {rs : Array Endpoint} (hr : RecordsHold A rs)
    {q : QuadLabels} {axis : Bool} {ref : CapRef} {ps : List ℕ} {rate : QuadRate}
    (hc : quadSupportOK tb rs q axis ref ps rate = true) :
    0 ≤ (quadSupportExpr b rs q axis ref rate).eval z := by
  obtain ⟨a,b',c,d⟩ := q
  simp only [quadSupportOK,Bool.and_eq_true] at hc
  have hq := hc.1.1
  simp only [areaQuadOK,ite_true,Bool.and_eq_true] at hq
  have hQ := quadConvex_sound ht hq.1.2
  obtain ⟨hx,hy⟩ := signed_quad_pos hQ
  have hp := S.capProduct_le hb ht hr hx hy hc.1.2
  have hf := S.quad_rate ht hc.1.1 hc.2
  simp only [sgArea,ite_true] at hf
  simp only [signedExpr_eval,Bracket.eval,sgArea,ite_true] at hp
  simp only [quadSupportExpr,eval_minus,eval_times,eval_k,signedExpr_eval,Bracket.eval,sgArea,ite_true,Rat.cast_mul]
  norm_num
  linarith only [hp,hf]

end
end Heilbronn.Ten.OneCorner.LowerCentralBothSides
