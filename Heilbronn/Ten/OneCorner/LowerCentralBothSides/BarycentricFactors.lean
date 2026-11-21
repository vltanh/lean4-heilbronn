module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.ScalarStages
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.SupportFactors

/-! Barycentric affine factors retain the actual vertex tests and the earlier area endpoints. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralBothSides

open Cover SignTrace Cert Expr IntervalCertificate
open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (BaryTest Endpoint areaVars recordAt bary_upper)
open CentralPairThreeCaps (RecordsHold record_sound signedExpr signedExpr_eval endpointOK endpoint_cast lowOK)
open Pentagon (triangleInside hasSign_sound)

def vertexCeiling (tb : List SFact) (rs : Array Endpoint) (r : BaryTest) (j ref : ℕ) : Option ℚ :=
  if j == r.start || j == r.finish then some 0 else do
    let t : Bracket := (r.start,r.finish,j)
    let sg ← t.read tb
    let e := recordAt rs ref
    if endpointOK tb t sg e && (e.lower == (sg != r.sign)) then
      some (if e.lower then -e.value else e.value)
    else none

structure BarycentricFactor where
  test : BaryTest
  outer : ℕ
  first : ℕ
  second : ℕ
  third : ℕ
  atFirst : ℕ
  atSecond : ℕ
  atThird : ℕ

def BarycentricFactor.ceiling (w : BarycentricFactor) (tb : List SFact) (rs : Array Endpoint) : Option ℚ := do
  let (a,b,c) := w.test.hull
  let va ← vertexCeiling tb rs w.test a w.atFirst
  let vb ← vertexCeiling tb rs w.test b w.atSecond
  let vc ← vertexCeiling tb rs w.test c w.atThird
  pure (max va (max vb vc))

def BarycentricFactor.check (w : BarycentricFactor) (tb : List SFact) (rs : Array Endpoint) : Bool :=
  let e := recordAt rs w.outer
  let (a,b,c) := w.test.hull
  let p := w.test.point
  triangleInside tb (a,b,c) true p && endpointOK tb (a,b,c) true e && !e.lower &&
    lowOK tb rs (b,c,p) w.first && lowOK tb rs (c,a,p) w.second && lowOK tb rs (a,b,p) w.third &&
    (w.ceiling tb rs).isSome

def BarycentricFactor.expr (w : BarycentricFactor) (tb : List SFact) (rs : Array Endpoint) : Expr :=
  let (a,b,c) := w.test.hull
  let n := (recordAt rs w.outer).value
  let p := (recordAt rs w.first).value
  let q := (recordAt rs w.second).value
  let r := (recordAt rs w.third).value
  let u := (w.ceiling tb rs).getD 0
  let test (j : ℕ) := signedExpr (w.test.start,w.test.finish,j) w.test.sign
  k p*test a+k q*test b+k r*test c+k ((n-(p+q+r))*u)-k n*test w.test.point

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z
local notation "A" => areaVars V

private theorem orientation_neg (sg : Bool) (x : ℝ) : sgArea (!sg) x = -sgArea sg x := by
  cases sg <;> simp [sgArea]

theorem Core.vertex_ceiling (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {rs : Array Endpoint} (hr : RecordsHold A rs)
    {r : BaryTest} {j ref : ℕ} {value : ℚ} (hc : vertexCeiling tb rs r j ref = some value) :
    sgArea r.sign (sarea (V r.start) (V r.finish) (V j)) ≤ (value : ℝ) := by
  by_cases he : j = r.start ∨ j = r.finish
  · have hv : value = 0 := (by simpa [vertexCeiling,he] using hc : (0 : ℚ) = value).symm
    subst value
    rcases he with rfl | rfl
    · norm_num [sarea_self₁₃,sgArea]
    · norm_num [sarea_self₂₃,sgArea]
  · rcases hs : Bracket.read (r.start,r.finish,j) tb with _ | sg
    · simp [vertexCeiling,Bool.or_eq_true,beq_iff_eq,he,hs] at hc
    let e := recordAt rs ref
    have hc' : (endpointOK tb (r.start,r.finish,j) sg e = true ∧ e.lower = (sg != r.sign)) ∧
        (if e.lower then -e.value else e.value) = value := by
      simpa [vertexCeiling,Bool.or_eq_true,beq_iff_eq,he,hs,Bool.and_eq_true,e] using hc
    have hh := endpoint_cast ht (record_sound (S.domain.area_vars 0).1 hr ref) hc'.1.1
    simp only [signedExpr_eval,Bracket.eval] at hh
    change if e.lower then (e.value : ℝ) ≤ sgArea sg (sarea (V r.start) (V r.finish) (V j))
      else sgArea sg (sarea (V r.start) (V r.finish) (V j)) ≤ (e.value : ℝ) at hh
    by_cases hsg : sg = r.sign
    · subst sg
      simp [hc'.1.2] at hh
      have hv : e.value = value := by simpa [hc'.1.2] using hc'.2
      exact hv ▸ hh
    · have he : r.sign = !sg := by
        cases hs' : r.sign <;> cases sg
        · exact (hsg hs'.symm).elim
        · rfl
        · rfl
        · exact (hsg hs'.symm).elim
      have le : e.lower = true := by simp [hc'.1.2,hsg]
      have hv : -e.value = value := by simpa [le] using hc'.2
      rw [he,orientation_neg,← hv,Rat.cast_neg]
      exact neg_le_neg (by simpa [le] using hh)

private theorem Core.lower_read (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {rs : Array Endpoint} (hr : RecordsHold A rs)
    {t : Bracket} {i : ℕ} (hc : lowOK tb rs t i = true) :
    0 ≤ ((recordAt rs i).value : ℝ) ∧ ((recordAt rs i).value : ℝ) ≤ t.eval V := by
  simp only [lowOK,Bool.and_eq_true,decide_eq_true_eq] at hc
  refine ⟨by exact_mod_cast hc.2,?_⟩
  simpa only [hc.1.2,ite_true,sgArea,signedExpr_eval] using endpoint_cast ht (record_sound (S.domain.area_vars 0).1 hr i) hc.1.1

theorem Core.barycentric_factor (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {rs : Array Endpoint} (hr : RecordsHold A rs)
    {w : BarycentricFactor} (hc : w.check tb rs = true) : 0 ≤ (w.expr tb rs).eval z := by
  obtain ⟨⟨⟨a,b,c⟩,p,i,j,sg⟩,n,f₁,f₂,f₃,v₁,v₂,v₃⟩ := w
  simp only [BarycentricFactor.check,Bool.and_eq_true,Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨htI,hn⟩,hdown⟩,hp⟩,hq⟩,hrf⟩,hmax⟩ := hc
  simp only [triangleInside,Bool.and_eq_true] at htI
  have hin : InTriangle (V p) (V a) (V b) (V c) := by
    exact ⟨hasSign_sound ht htI.1.1,hasSign_sound ht htI.1.2,hasSign_sound ht htI.2⟩
  let N : ℝ := (recordAt rs n).value
  let e₁ : ℝ := (recordAt rs f₁).value
  let e₂ : ℝ := (recordAt rs f₂).value
  let e₃ : ℝ := (recordAt rs f₃).value
  have eqn : sarea (V a) (V b) (V c) ≤ N := by
    simpa [hdown,signedExpr_eval,Bracket.eval,sgArea,N] using endpoint_cast ht (record_sound (S.domain.area_vars 0).1 hr n) hn
  obtain ⟨hp₀,hp'⟩ := S.lower_read ht hr hp
  obtain ⟨hq₀,hq'⟩ := S.lower_read ht hr hq
  obtain ⟨hr₀,hr'⟩ := S.lower_read ht hr hrf
  let r : BaryTest := ⟨(a,b,c),p,i,j,sg⟩
  have hmax' : (do
      let x ← vertexCeiling tb rs r a v₁
      let y ← vertexCeiling tb rs r b v₂
      let w ← vertexCeiling tb rs r c v₃
      pure (max x (max y w))).isSome = true := hmax
  rcases hA : vertexCeiling tb rs r a v₁ with _ | aa
  · simp [hA] at hmax'
  rcases hB : vertexCeiling tb rs r b v₂ with _ | bb
  · simp [hA,hB] at hmax'
  rcases hC : vertexCeiling tb rs r c v₃ with _ | cc
  · simp [hA,hB,hC] at hmax'
  have eq : (⟨r,n,f₁,f₂,f₃,v₁,v₂,v₃⟩ : BarycentricFactor).ceiling tb rs = some (max aa (max bb cc)) := by
    simp [BarycentricFactor.ceiling,r] at hA hB hC ⊢
    simp [hA,hB,hC]
  have va := S.vertex_ceiling ht hr hA
  have vb := S.vertex_ceiling ht hr hB
  have vc := S.vertex_ceiling ht hr hC
  have hN := (inTri_pos hin).trans_le eqn
  have hb := bary_upper (I := V i) (J := V j) hin sg eqn hp₀ hq₀ hr₀ hp' hq' hr' le_rfl le_rfl le_rfl
  rw [le_div_iff₀ hN] at hb
  have hsum := sarea_add_sarea_add_sarea (V a) (V b) (V c) (V p)
  have hrem : 0 ≤ N-(e₁+e₂+e₃) := by
    simp only [Bracket.eval] at hp' hq' hr'
    linarith only [eqn,hp',hq',hr',hsum]
  have hle := mul_le_mul_of_nonneg_left (max_le_max va (max_le_max vb vc)) hrem
  change 0 ≤ (BarycentricFactor.expr ⟨r,n,f₁,f₂,f₃,v₁,v₂,v₃⟩ tb rs).eval z
  simp only [BarycentricFactor.expr,eq,Option.getD_some,eval_times,eval_plus,eval_minus,eval_k,
    signedExpr_eval,Bracket.eval,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_max,r]
  linarith only [hb,hle]

end
end Heilbronn.Ten.OneCorner.LowerCentralBothSides
