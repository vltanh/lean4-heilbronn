module

public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Intervals
public import Heilbronn.Ten.OneCorner.Pentagon.SpecialCosts

/-! Each factor in a fixed product is nonnegative on its checked leaf. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairSidePairTop

open Cover SignTrace Cert Cert.Expr
open TwoLowerSideTop (Endpoints coordinates physicalPoint coord unitCoordinates coord_eval bracket eval_bracket withSign)
open Pentagon (σ triangleCost quadCost QuadLabels areaTriangleOK areaQuadOK spreadOK spreadOrder
  labelsOK_sound quadConvex_sound quadInside_sound separate_sound orientedQuad atLabels)
open Nine.QuadrilateralHull (quadArea)

def affineExpr (b : Endpoints) (i : ℕ) : Expr :=
  let x := coord b
  if i < 28 then
    if i % 2 = 0 then x (i/2)-k (b (i/2)).1 else k (b (i/2)).2-x (i/2)
  else if i = 28 then x 0-x 2
  else if i = 29 then x 1-x 3
  else if i = 30 then k 9*x 10-k 5*x 1-k 2-k 2*x 8
  else if i = 31 then k 2*x 1+k 2*x 8+k 5-k 9*x 10
  else if i = 32 then k 9*x 11-k 2*x 2-k 2*x 9
  else k 5*x 2+k 2*x 9-k 9*x 11

def quadExpr (b : Endpoints) (q : QuadLabels) : Expr :=
  bracket b (q.1,q.2.1,q.2.2.1)+bracket b (q.1,q.2.2.1,q.2.2.2)

def dropOK (tb : List SFact) (i : ℕ) (t : Bracket) (ps : List ℕ) : Bool :=
  decide (i < 14) && wingSlots.any fun (u,sg,_,j) => t == u && i == j && areaTriangleOK tb t sg ps

inductive Factor
  | affine (i : ℕ)
  | triangle (t : Bracket) (positive : Bool) (inside : List ℕ)
  | quad (q : QuadLabels) (inside : List ℕ)
  | drop (i : ℕ) (t : Bracket) (inside : List ℕ)
  | spread (q : QuadLabels) (u v i j : ℕ) (positive : Bool)
  | side (i : ℕ) (vertical : Bool)
  | top (vertical product : Bool) (inside : List ℕ)
  | pairSupport
  | topCount
  | centralQuad

def Factor.expression (b : Endpoints) : Factor → Expr :=
  let x := coord b
  fun f => match f with
  | .affine i => affineExpr b i
  | .triangle t sg ps => withSign sg (bracket b t)-k (triangleCost ps.length)
  | .quad q ps => quadExpr b q-k (quadCost ps.length)
  | .drop i _ ps => x i-k (triangleCost ps.length)
  | .spread q u v i j sg => quadExpr b q-k ((1457/250)*σ)+
    withSign sg (bracket b (j,u,v)-bracket b (i,u,v))
  | .side i v => (if v then x 2-x (2*i-5) else x (2*i-6)-x 1)-k σ
  | .top v p ps =>
    let diff := if v then x 13-x 2 else x 12-x 3
    (if p then (1-x (if v then 3 else 2))*diff else diff)-k (triangleCost ps.length)
  | .pairSupport => x 2*x 1*(1-x 1)-k σ*(1+k 2*x 1)
  | .topCount => (1-x 2)*(1-x 3)-k σ
  | .centralQuad => 1-(x 0-x 2)*(x 1-x 3)-k (8*σ)

def Factor.ready (tb : List SFact) : Factor → Bool
  | .affine i => i ≤ 33
  | .triangle t sg ps => areaTriangleOK tb t sg ps
  | .quad q ps => areaQuadOK tb q true ps
  | .drop i t ps => dropOK tb i t ps
  | .spread q u v i j _ => spreadOK tb q true u v i j (1457/250)
  | .side i _ => decide (i = 7 ∨ i = 8)
  | .top _ _ ps => areaTriangleOK tb (3,4,9) false ps
  | .pairSupport | .topCount | .centralQuad => true

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z
local notation "s" => (93/1000 : ℝ)

theorem Core.affine_sound (S : Core h c d f Y Z P Q R) {b : Endpoints} (hb : TwoLowerSideTop.Box b z)
    (hw : ∀ i, (b i).1 < (b i).2) (i : ℕ) (hi : i ≤ 33) :
    0 ≤ (affineExpr b i).eval (unitCoordinates b z) := by
  by_cases small : i < 28
  · by_cases even : i % 2 = 0 <;> simp [affineExpr,small,even,hw]
    · exact (hb (i/2)).1
    · exact (hb (i/2)).2
  · have cases : i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 := by omega
    obtain ⟨xl,xh,yl,yh⟩ := S.pair_affine
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [affineExpr,coord_eval _ _ hw,coordinates]
    all_goals linarith only [S.anchors.2.1,S.anchors.2.2.2.2.1,xl,xh,yl,yh]

theorem Core.side_cost (S : Core h c d f Y Z P Q R) (i : ℕ) (hi : i = 7 ∨ i = 8) :
    s ≤ (V i).1-c ∧ s ≤ d-(V i).2 := by
  have get {T : Point} (hmem : T ∈ unitSquare)
      (hfloor : s ≤ -sarea (c,0) (1,d) T) : s ≤ T.1-c ∧ s ≤ d-T.2 := by
    have d₀ := S.anchors.1
    have d₁ := S.anchors.2.1.trans S.anchors.2.2.1.le
    have c₀ := S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1
    have c₁ := S.anchors.2.2.2.2.2
    unfold sarea at hfloor
    have p := mul_nonneg (sub_nonneg.mpr c₁.le) hmem.2.2.1
    have q := mul_nonneg d₀.le (sub_nonneg.mpr hmem.2.1)
    have hx : 0 ≤ T.1-c := nonneg_of_mul_nonneg_right (by linarith only [hfloor,p]) d₀
    have hy : 0 ≤ d-T.2 := nonneg_of_mul_nonneg_right (by linarith only [hfloor,q]) (sub_pos.mpr c₁)
    exact ⟨by linarith only [hfloor,p,mul_le_mul_of_nonneg_right d₁ hx],
      by linarith only [hfloor,q,mul_nonneg c₀.le hy]⟩
  rcases hi with rfl | rfl
  · have t := S.area_floor 3 2 7 (positive := by change 0 < sarea (1,d) (c,0) P; rw [sarea_swap₁₂]; exact neg_pos.mpr S.rightP)
    change s ≤ sarea (1,d) (c,0) P at t
    rw [sarea_swap₁₂] at t
    exact get (S.square 2) t
  · have t := S.area_floor 3 2 8 (positive := S.innerC.1)
    change s ≤ sarea (1,d) (c,0) Q at t
    rw [sarea_swap₁₂] at t
    exact get (S.square 3) t

theorem Core.drop_cost (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {i : ℕ} {t : Bracket} {ps : List ℕ}
    (hc : dropOK tb i t ps = true) : (triangleCost ps.length : ℝ) ≤ z i := by
  simp only [dropOK,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at hc
  obtain ⟨hi,⟨⟨u,sg,a,b⟩,hm,ok⟩⟩ := hc
  simp only [beq_iff_eq] at ok
  obtain ⟨⟨rfl,rfl⟩,hf⟩ := ok
  have floor := S.domain.triangle_checked ht hf
  rw [wingSlot_sound hm] at floor
  have a₀ : augmented z a ≤ 1 := by
    rcases wingSlot_first hm with rfl | rfl <;> simp [augmented,coordinates]
    · exact S.anchors.2.2.1.le
    · exact S.anchors.2.2.2.2.2.le
  have x₀ : 0 ≤ z i := by
    have p := (S.base_box i).1
    have q : (0 : ℝ) ≤ (IntervalCertificate.Box.lower baseBox i : ℝ) := by exact_mod_cast base_lower_nonneg i
    exact q.trans p
  have value : augmented z i = z i := by simp [augmented, show i ≠ 14 by omega]
  rw [value] at floor
  have b := mul_le_mul_of_nonneg_right a₀ x₀
  linarith only [floor,b]

theorem Core.spread_sound (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {q : QuadLabels} {u v i j : ℕ} {sg : Bool}
    (hs : spreadOK tb q true u v i j (1457/250) = true) :
    0 ≤ sarea (V q.1) (V q.2.1) (V q.2.2.1) + sarea (V q.1) (V q.2.2.1) (V q.2.2.2) -
      (1457/250)*s + sgArea sg (sarea (V j) (V u) (V v)-sarea (V i) (V u) (V v)) := by
  rcases hp : spreadOrder q true i j with ⟨a,b,c,d⟩
  simp only [spreadOK,hp,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨hL,hq⟩,hu⟩,hv⟩,hAC⟩,hBD⟩,hij⟩,_⟩ := hs
  obtain ⟨hLt,hnd⟩ := labelsOK_sound hL
  have hQ := quadConvex_sound ht hq
  have hU := quadInside_sound ht hu
  have hV := quadInside_sound ht hv
  have hm := S.domain.selection [a,b,c,d,u,v] (by simp) hLt hnd
  have he : atLabels V [a,b,c,d,u,v] = ![V a,V b,V c,V d,V u,V v] := by funext k; fin_cases k <;> rfl
  rw [he] at hm
  have hspread := (QuadrilateralSpread.abs_diagonal_spread (by norm_num : 0 < s) hQ hU hV
    (separate_sound ht hBD) (separate_sound ht hAC) (by linarith only [hm])).1
  have e : sarea (V q.1) (V q.2.1) (V q.2.2.1)+sarea (V q.1) (V q.2.2.1) (V q.2.2.2) =
      2*quadArea (V a) (V b) (V c) (V d) := by
    rcases q with ⟨a₀,b₀,c₀,d₀⟩
    by_cases ht : (i = a₀ ∧ j = c₀) ∨ (i = c₀ ∧ j = a₀)
    all_goals
      simp [spreadOrder,orientedQuad,ht] at hp
      obtain ⟨rfl,rfl,rfl,rfl⟩ := hp
      simp [quadArea,sarea]
      ring
  rw [e]
  have root : (707/500 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have absUpper : |sarea (V j) (V u) (V v)-sarea (V i) (V u) (V v)| =
      |sarea (V d) (V u) (V v)-sarea (V b) (V u) (V v)| := by
    rcases hij with ⟨hi,hj⟩ | ⟨hi,hj⟩
    · rw [hi,hj]
    · rw [hi,hj,abs_sub_comm]
  have signed : -|sarea (V j) (V u) (V v)-sarea (V i) (V u) (V v)| ≤
      sgArea sg (sarea (V j) (V u) (V v)-sarea (V i) (V u) (V v)) := by
    let gap := sarea (V j) (V u) (V v)-sarea (V i) (V u) (V v)
    change -|gap| ≤ sgArea sg gap
    cases sg
    · exact neg_le_neg (le_abs_self gap)
    · exact neg_abs_le gap
  rw [absUpper] at signed
  linarith only [hspread,root,signed]

theorem Core.factor_sound (S : Core h c d f Y Z P Q R) {b : Endpoints} (hb : TwoLowerSideTop.Box b z)
    (hw : ∀ i, (b i).1 < (b i).2) {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    (f : Factor) (hf : f.ready tb = true) :
    0 ≤ (f.expression b).eval (unitCoordinates b z) := by
  cases f with
  | affine i => exact S.affine_sound hb hw i (decide_eq_true_eq.mp hf)
  | triangle t sg ps =>
    have h := S.domain.triangle_checked ht hf
    cases sg <;> simp [Factor.expression,withSign,sgArea,eval_bracket _ _ hw] at h ⊢ <;> linarith only [h]
  | quad q ps =>
    have h := S.domain.quad_checked ht hf
    rcases q with ⟨a,b,c,d⟩
    simp [Factor.expression,quadExpr,eval_bracket _ _ hw,Bracket.eval,quadArea] at h ⊢
    linarith only [h]
  | drop i t ps =>
    have p := S.drop_cost ht hf
    simp [Factor.expression,coord_eval _ _ hw]
    linarith only [p]
  | spread q u v i j sg =>
    have spread := S.spread_sound (sg := sg) ht hf
    cases sg <;> simp [Factor.expression,quadExpr,withSign,sgArea,eval_bracket _ _ hw,Bracket.eval,σ]
      at spread ⊢ <;> linarith only [spread]
  | side i vertical =>
    have hi : i = 7 ∨ i = 8 := decide_eq_true_eq.mp hf
    have p := S.side_cost i hi
    rcases hi with rfl | rfl <;> cases vertical <;>
      norm_num [Factor.expression,coord_eval _ _ hw,physicalPoint,coordinates,σ] at p ⊢ <;>
      linarith only [p.1,p.2]
  | top vertical product ps =>
    have h := S.domain.triangle_checked ht hf
    change (triangleCost ps.length : ℝ) ≤ -sarea (1,d) (f,1) R at h
    rw [← sarea_swap₂₃ (1,d) (f,1) R] at h
    obtain ⟨x,y,_⟩ := S.top_costs h
    have r : f < R.1 ∧ d < R.2 := TopPair.top_position S.anchors (S.square 4) S.topR
    have hdx := mul_nonneg S.anchors.1.le (sub_nonneg.mpr r.1.le)
    have hfy := mul_nonneg S.anchors.2.2.2.1.le (sub_nonneg.mpr r.2.le)
    cases vertical <;> cases product <;>
      norm_num [Factor.expression,coord_eval _ _ hw,coordinates] <;> linarith only [x,y,hdx,hfy]
  | pairSupport =>
    simp [Factor.expression,coord_eval _ _ hw,coordinates,σ]
    linarith only [S.pairSupport]
  | topCount =>
    simp [Factor.expression,coord_eval _ _ hw,coordinates,σ]
    linarith only [(S.top_costs S.top_clearance).2.2]
  | centralQuad =>
    have cap := S.central_capacity
    unfold centralArea at cap
    simp [Factor.expression,coord_eval _ _ hw,coordinates,σ]
    linarith only [cap]

end

end Heilbronn.Ten.OneCorner.CentralPairSidePairTop
