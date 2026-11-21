module

public import Heilbronn.Ten.OneCorner.TopTriple.InitialSigns
public import Heilbronn.Ten.OneCorner.TopTriple.FastAreas
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.ScalarAreas
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.LineTests

/-! Initial actual triangle bounds and the area signs forced by a coordinate box. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open Pentagon (labelsOK labelsOK_sound areaTriangleOK triangleCost hasSign_sound)
open LowerCentralSidePair (Domain Seed CapSource Endpoint signedPoly signedPoly_eval areaVars
  areaVars_index signed_areaVars_index valid orient_of_side opposite_orient)
open TwoLowerSideTop (coordinates physicalPoint)

def tableSupport (scope : Scope) (is : List ℕ) : Bool :=
  scope.hasLower || is.all (fun i => i != 4 && i != 5)

def boxCap (scope : Scope) (b : Box) (t : Bracket) (sg : Bool) (cap : ℚ) : Bool :=
  let p := signedPoly t sg
  tableSupport scope p.support && p.multiaffine &&
    (endpoints b.lower b.upper p.support).all (fun w => determinantLE (fill id (fun _ => 0) w) t sg cap)

theorem eval_tableCoordinates {scope : Scope} {p : Polynomial} {x : ℕ → ℝ}
    (hc : tableSupport scope p.support = true) :
    p.eval (tableCoordinates scope.hasLower x) = p.eval x := by
  apply p.eval_congr
  intro i hi
  simp only [tableSupport,Bool.or_eq_true,List.all_eq_true,Bool.and_eq_true,bne_iff_ne] at hc
  rcases hc with h | h
  · simp [tableCoordinates,h]
  · obtain ⟨h₁,h₂⟩ := h i hi
    simp [tableCoordinates,h₁,h₂]

theorem boxCap_sound {scope : Scope} {b : Box} {t : Bracket} {sg : Bool} {cap : ℚ} {x : ℕ → ℝ}
    (hb : b.Holds (tableCoordinates scope.hasLower x)) (hc : boxCap scope b t sg cap = true) :
    sgArea sg (t.eval (physicalPoint x)) ≤ (cap : ℝ) := by
  simp only [boxCap,Bool.and_eq_true] at hc
  obtain ⟨w,hw,h⟩ := (signedPoly t sg).exists_cornerValue_ge hc.1.2 b.lower b.upper _ (fun i _ => hb i)
  rw [eval_tableCoordinates hc.1.1,signedPoly_eval] at h
  rw [Polynomial.cornerValue,Polynomial.evalRat_cast,signedPoly_eval] at h
  exact h.trans (determinantLE_sound (List.all_eq_true.mp hc.2 w hw))

def seedCheck (scope : Scope) (b : Box) (tb : List SFact) (value : ℚ) (src : Seed) : Bool :=
  valid src.triangle && match src with
  | .cost t sg ps => areaTriangleOK tb t sg ps && decide (value ≤ triangleCost ps.length)
  | .cap t sg .box => t.read tb == some sg && boxCap scope b t sg value
  | .cap t sg .unit => t.read tb == some sg && decide (1 ≤ value)
  | .cap _ _ .sidePair => false
  | .floor t sg => t.read tb == some sg && boxCap scope b t (!sg) (-value)

theorem seed_sound {scope : Scope} {x : ℕ → ℝ} {b : Box} {tb : List SFact}
    (S : Domain (physicalPoint x)) (ht : AllHold (SFact.Holds (physicalPoint x)) tb)
    (hb : b.Holds (tableCoordinates scope.hasLower x)) {seed : Seed} {value : ℚ}
    (hc : seedCheck scope b tb value seed = true) : (seed.endpoint value).Holds (areaVars (physicalPoint x)) := by
  cases seed with
  | cost t sg ps =>
    simp only [seedCheck,Seed.triangle,Bool.and_eq_true,decide_eq_true_eq] at hc
    simp only [Seed.endpoint,Seed.triangle,Endpoint.Holds,ite_true]
    rw [areaVars_index t hc.1]
    have hh : (value : ℝ) ≤ (triangleCost ps.length : ℝ) := by exact_mod_cast hc.2.2
    have lo := S.triangle_checked ht hc.2.1
    have hs := hasSign_sound ht (show Pentagon.hasSign tb t sg = true from
      by simp only [areaTriangleOK,Bool.and_eq_true] at hc; exact hc.2.1.1.2)
    rw [sgArea_eq_abs hs] at lo
    exact hh.trans lo
  | cap t sg src =>
    cases src
    · simp only [seedCheck,Seed.triangle,Bool.and_eq_true,beq_iff_eq] at hc
      change areaVars (physicalPoint x) (LowerCentralSidePair.areaIndex t) ≤ (value : ℝ)
      rw [← signed_areaVars_index t sg ht hc.1 hc.2.1]
      exact boxCap_sound hb hc.2.2
    · simp only [seedCheck,Seed.triangle,Bool.and_eq_true,decide_eq_true_eq] at hc
      change areaVars (physicalPoint x) (LowerCentralSidePair.areaIndex t) ≤ (value : ℝ)
      exact (S.area_vars _).2.trans (by exact_mod_cast hc.2.2)
    · simp [seedCheck] at hc
  | floor t sg =>
    simp only [seedCheck,Seed.triangle,Bool.and_eq_true,beq_iff_eq] at hc
    change (value : ℝ) ≤ areaVars (physicalPoint x) (LowerCentralSidePair.areaIndex t)
    rw [← signed_areaVars_index t sg ht hc.1 hc.2.1]
    have h := boxCap_sound hb hc.2.2
    cases sg <;> simp [sgArea] at h ⊢ <;> linarith only [h]

theorem box_forces_sign {scope : Scope} {x : ℕ → ℝ} {b : Box} {t : Bracket}
    {sg : Bool} {cap : ℚ} (S : Domain (physicalPoint x)) (hb : b.Holds (tableCoordinates scope.hasLower x))
    (hl : labelsOK [t.1,t.2.1,t.2.2] = true) (hc : boxCap scope b t (!sg) cap = true)
    (hcap : cap < 93/1000) : SFact.Holds (physicalPoint x) (t.fact sg) := by
  obtain ⟨a,b',c⟩ := t
  obtain ⟨hLt,hnd⟩ := labelsOK_sound hl
  simp [List.nodup_cons] at hnd
  have hm := S.abs_clearance (hLt a (by simp)) (hLt b' (by simp)) (hLt c (by simp)) hnd.1.1 hnd.2 hnd.1.2
  have hn := S.nonzero (hLt a (by simp)) (hLt b' (by simp)) (hLt c (by simp)) hnd.1.1 hnd.2 hnd.1.2
  have hcap' : (cap : ℝ) < 93/1000 := by
    have h : (cap : ℝ) < ((93/1000 : ℚ) : ℝ) := Rat.cast_lt.mpr hcap
    norm_num at h ⊢
    exact h
  have upper := boxCap_sound hb hc
  apply Bracket.fact_intro (a,b',c) sg
  by_contra hfail
  have hv := orient_of_side (opposite_orient hn hfail)
  change sgArea (!sg) (sarea (physicalPoint x a) (physicalPoint x b') (physicalPoint x c)) ≤ (cap : ℝ) at upper
  rw [sgArea_eq_abs hv] at upper
  exact (hm.trans upper).not_gt hcap'

end Heilbronn.Ten.OneCorner.TopTriple
