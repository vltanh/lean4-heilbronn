module

public import Heilbronn.Ten.OneCorner.Pentagon.GlobalFactors
public import Heilbronn.Ten.OneCorner.Pentagon.FactorGeometry
public import Heilbronn.Ten.OneCorner.Pentagon.CaseTypes
public import Heilbronn.Ten.OneCorner.Pentagon.RayExclusions

/-! The eight leaf exclusions given directly by geometric capacity. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Cover SignTrace Cert.Expr

def clusteredOrder (hull sector : Bracket) : Bracket :=
  let (a,b,c) := hull
  if b = sector.2.1 then (a,b,c) else (a,c,b)

def geometricOK (tb : List SFact) : GeometricClosure → Bool
  | .clustered hull r sector (p,q) =>
    let t := clusteredOrder hull sector
    let (a,b,c) := t
    labelsOK [a,b,c,r,p,q] && (sector == (a,b,r)) &&
      insideEither tb t r && insideEither tb t p && insideEither tb t q &&
      insideEither tb sector p && insideEither tb sector q
  | .four (a,b,c) (i,j,k,l) =>
    labelsOK [a,b,c,i,j,k,l] &&
      ([i,j,k,l].all (triangleInside tb (a,b,c) true) || [i,j,k,l].all (triangleInside tb (a,b,c) false))
  | .cap t (p,q) =>
    (t == (3,4,5)) && labelsOK [3,4,5,p,q] && hasSign tb (3,4,5) true &&
      insideEither tb t p && insideEither tb t q

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "z" => coordinates h c d f X Y Z P Q
local notation "V" => physicalPoint z
local notation "s" => (93 / 1000 : ℝ)

private theorem from_triangle_sign {w : ℕ → Point} {tb : List SFact} {a b c r : ℕ}
    (ht : AllHold (SFact.Holds w) tb) {sg : Bool}
    (hr : triangleInside tb (a,b,c) sg r = true) :
    if sg then InTriangle (w r) (w a) (w b) (w c) else InTriangle (w r) (w a) (w c) (w b) := by
  simp only [triangleInside,Bool.and_eq_true] at hr
  have h₁ := hasSign_sound ht hr.1.1
  have h₂ := hasSign_sound ht hr.1.2
  have h₃ := hasSign_sound ht hr.2
  cases sg <;> simp [OrientHolds,Bracket.eval] at h₁ h₂ h₃ ⊢
  · refine ⟨?_,?_,?_⟩
    · rw [sarea_swap₁₂]; exact neg_pos.mpr h₃
    · rw [sarea_swap₁₂]; exact neg_pos.mpr h₂
    · rw [sarea_swap₁₂]; exact neg_pos.mpr h₁
  · exact ⟨h₁,h₂,h₃⟩

theorem LowerCore.four_false (S : LowerCore h c d f X Y Z P Q) (a b c i j k l : ℕ)
    (hL : labelsOK [a,b,c,i,j,k,l] = true)
    (hI : ∀ r ∈ [i,j,k,l], InTriangle (V r) (V a) (V b) (V c)) : False := by
  obtain ⟨hl,hn⟩ := labelsOK_sound hL
  let W : Fin 4 → Point := ![V i,V j,V k,V l]
  have hh (p : Fin 4) : InTriangle (W p) (V a) (V b) (V c) := by
    fin_cases p <;> apply hI <;> simp
  have hm := S.selection [a,b,c,i,j,k,l] (by simp) hl hn
  have hEq : atLabels V [a,b,c,i,j,k,l] = Nine.CornerFamilies.sevenConfig (V a) (V b) (V c) W := by
    funext p
    fin_cases p <;> rfl
  rw [hEq] at hm
  have hlo := TriangleOccupancy.fourInteriorPointBound (V a) (V b) (V c) W (by norm_num) hh hm
  have root : (11/5 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hsq : ∀ r ∈ [a,b,c,i,j,k,l], V r ∈ unitSquare := fun r hr => S.square_physical ⟨r,hl r hr⟩
  have hArea := Nine.CornerFamilies.triangleArea_le_half_of_mem_unitSquare (V a) (V b) (V c)
    (hsq a (by simp)) (hsq b (by simp)) (hsq c (by simp))
  linarith only [hlo,hArea,root]

theorem LowerCore.geometric_false (S : LowerCore h c d f X Y Z P Q) (huv : Y.2 ≤ Y.1)
    {tb : List SFact} (ht : AllHold (SFact.Holds V) tb) {g : GeometricClosure}
    (hg : geometricOK tb g = true) : False := by
  cases g with
  | clustered hull r sector inner =>
    obtain ⟨p,q⟩ := inner
    rcases hpre : clusteredOrder hull sector with ⟨a,b,c⟩
    simp only [geometricOK,hpre,Bool.and_eq_true,beq_iff_eq] at hg
    obtain ⟨⟨⟨⟨⟨⟨hl,he⟩,hr⟩,hp⟩,hq⟩,hp'⟩,hq'⟩ := hg
    subst sector
    obtain ⟨hLt,hnd⟩ := labelsOK_sound hl
    have hm := S.selection [a,b,c,r,p,q] (by simp) hLt hnd
    have hEq : atLabels V [a,b,c,r,p,q] = ![V a,V b,V c,V r,V p,V q] := by
      funext i; fin_cases i <;> rfl
    rw [hEq] at hm
    have hsq : ∀ j ∈ [a,b,c,r,p,q], V j ∈ unitSquare := fun j hj => S.square_physical ⟨j,hLt j hj⟩
    exact clustered_false (hsq a (by simp)) (hsq b (by simp)) (hsq c (by simp))
      (insideEither_sound ht hr) (insideEither_sound ht hp) (insideEither_sound ht hq)
      (insideEither_sound ht hp') (insideEither_sound ht hq') hm
  | four hull inner =>
    obtain ⟨a,b,c⟩ := hull
    obtain ⟨i,j,k,l⟩ := inner
    simp only [geometricOK,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true] at hg
    obtain ⟨hl,hI | hI⟩ := hg
    · exact S.four_false a b c i j k l hl (fun r hr => from_triangle_sign ht (hI r hr))
    · have hn : labelsOK [a,c,b,i,j,k,l] = true := by
        have hp : List.Perm [a,b,c,i,j,k,l] [a,c,b,i,j,k,l] := .cons _ (List.Perm.swap ..)
        obtain ⟨hLt,hnd⟩ := labelsOK_sound hl
        simp only [labelsOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
        exact ⟨fun r hr => hLt r ((hp.mem_iff).mpr hr),hp.nodup_iff.mp hnd⟩
      exact S.four_false a c b i j k l hn (fun r hr => from_triangle_sign ht (hI r hr))
  | cap hull inner =>
    obtain ⟨p,q⟩ := inner
    simp only [geometricOK,Bool.and_eq_true,beq_iff_eq] at hg
    obtain ⟨⟨⟨⟨rfl,hl⟩,hsg⟩,hp⟩,hq⟩ := hg
    have hlow : (triangleCost [p,q].length : ℝ) ≤ |sarea (V 3) (V 4) (V 5)| :=
      S.triangle_cost (ps := [p,q])
        (by simp) (labelsOK_sound hl).1 (labelsOK_sound hl).2 (by
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl | rfl
        · exact insideEither_sound ht hp
        · exact insideEither_sound ht hq)
    have hp := hasSign_sound ht hsg
    change 0 < sarea (V 3) (V 4) (V 5) at hp
    rw [abs_of_pos hp] at hlow
    have hhi := S.global_nonnegative huv .CAPDFY
    norm_num [GlobalSlack.expr,Bracket.eval,σ,triangleCost] at hhi hlow
    linarith only [hhi,hlow]

theorem Core.four_false (S : Core h c d f X Y Z P Q) (a b c i j k l : ℕ)
    (hL : labelsOK [a,b,c,i,j,k,l] = true)
    (hI : ∀ r ∈ [i,j,k,l], InTriangle (V r) (V a) (V b) (V c)) : False :=
  S.lowerCore.four_false a b c i j k l hL hI

theorem Core.geometric_false (S : Core h c d f X Y Z P Q) (huv : Y.2 ≤ Y.1)
    {tb : List SFact} (ht : AllHold (SFact.Holds V) tb) {g : GeometricClosure}
    (hg : geometricOK tb g = true) : False :=
  S.lowerCore.geometric_false huv ht hg


end
end Heilbronn.Ten.OneCorner.Pentagon
