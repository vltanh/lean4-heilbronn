module

public import Heilbronn.Ten.OneCorner.Pentagon.FactorGeometry
public import Heilbronn.Ten.OneCorner.Pentagon.MeshBounds

/-! The four local mesh costs in the printed label order. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Cover SignTrace Cert.Expr
open Nine.CornerFamilies (MeshLabelled meshLabelled_reverse)

def meshContainers : MeshLabels → List (Bracket × ℕ)
  | (a,b,c,y,z,x) => [((b,a,c),y),((b,a,y),z),((a,c,y),x),((c,b,z),y),((a,c,z),x),((c,b,x),y),((b,a,x),z)]

def meshSlackOK (tb : List SFact) (l : MeshLabels) (sg : Bool) (index : ℕ) : Bool :=
  let (a,b,c,y,z,x) := l
  labelsOK (if sg then [b,a,c,x,y,z] else [c,a,b,z,y,x]) &&
    decide (index < 4) && hasSign tb (a,b,c) (!sg) &&
    (meshContainers l).all (fun p => insideEither tb p.1 p.2)

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "z" => coordinates h c d f X Y Z P Q
local notation "V" => physicalPoint z
local notation "s" => (93 / 1000 : ℝ)

theorem LowerCore.area_le_one (S : LowerCore h c d f X Y Z P Q) {a b c : ℕ}
    (ha : a < 10) (hb : b < 10) (hc : c < 10) :
    sarea (V a) (V b) (V c) ≤ 1 := by
  have h := Nine.CornerFamilies.triangleArea_le_half_of_mem_unitSquare (V a) (V b) (V c)
    (S.square_physical ⟨a,ha⟩) (S.square_physical ⟨b,hb⟩) (S.square_physical ⟨c,hc⟩)
  rw [triangleArea_eq] at h
  linarith only [h,le_abs_self (sarea (V a) (V b) (V c))]

theorem LowerCore.mesh_checked (S : LowerCore h c d f X Y Z P Q) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {l : MeshLabels} {sg : Bool} {index : ℕ}
    (hf : meshSlackOK tb l sg index = true) :
    0 ≤ (Factor.expr (.mesh l sg index)).eval (unitCoordinates z) := by
  rcases l with ⟨a',b',c',y,u,x⟩
  simp only [meshSlackOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hf
  obtain ⟨⟨⟨hl,hi⟩,hsg⟩,hm⟩ := hf
  have hmesh : MeshLabelled (V b') (V a') (V c') (V x) (V y) (V u) := by
    have get (t : Bracket) (i : ℕ) (hi : (t,i) ∈ meshContainers (a',b',c',y,u,x)) :=
      insideEither_sound ht (hm (t,i) hi)
    exact ⟨get (b',a',c') y (by simp [meshContainers]),get (b',a',y) u (by simp [meshContainers]),
      get (a',c',y) x (by simp [meshContainers]),get (c',b',u) y (by simp [meshContainers]),
      get (a',c',u) x (by simp [meshContainers]),get (c',b',x) y (by simp [meshContainers]),
      get (b',a',x) u (by simp [meshContainers])⟩
  have hsign := hasSign_sound ht hsg
  have index_cases : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by omega
  cases sg
  · obtain ⟨hLt,hnd⟩ := labelsOK_sound hl
    have hmin := S.selection [c',a',b',u,y,x] (by simp) hLt hnd
    have e : atLabels V [c',a',b',u,y,x] = ![V c',V a',V b',V u,V y,V x] := by
      funext i; fin_cases i <;> rfl
    rw [e] at hmin
    have hp : 0 < sarea (V c') (V a') (V b') := by
      rw [sarea_cycle (V b') (V c') (V a'),sarea_cycle (V a') (V b') (V c')]
      exact hsign
    obtain ⟨_,h₁,h₂,h₃,_,hk⟩ := mesh_bounds hp
      (S.area_le_one (hLt _ (by simp)) (hLt _ (by simp)) (hLt _ (by simp))) (meshLabelled_reverse hmesh) hmin
    rcases index_cases with rfl | rfl | rfl | rfl <;> norm_num [Factor.expr,meshExpr,signedExpr,Bracket.eval,σ]
    · linarith only [h₂,sarea_cycle (V b') (V c') (V a'),sarea_cycle (V a') (V b') (V c')]
    · linarith only [h₁,sarea_cycle (V b') (V c') (V a'),sarea_cycle (V a') (V b') (V c'),
        sarea_swap₁₂ (V a') (V c') (V x)]
    · linarith only [h₃,sarea_cycle (V b') (V c') (V a'),sarea_cycle (V a') (V b') (V c')]
    · linarith only [hk,sarea_swap₁₃ (V y) (V u) (V x)]
  · obtain ⟨hLt,hnd⟩ := labelsOK_sound hl
    have hmin := S.selection [b',a',c',x,y,u] (by simp) hLt hnd
    have e : atLabels V [b',a',c',x,y,u] = ![V b',V a',V c',V x,V y,V u] := by
      funext i; fin_cases i <;> rfl
    rw [e] at hmin
    have hp : 0 < sarea (V b') (V a') (V c') := by rw [sarea_swap₁₂]; exact neg_pos.mpr hsign
    obtain ⟨_,h₁,h₂,h₃,_,hk⟩ := mesh_bounds hp
      (S.area_le_one (hLt _ (by simp)) (hLt _ (by simp)) (hLt _ (by simp))) hmesh hmin
    rcases index_cases with rfl | rfl | rfl | rfl <;> norm_num [Factor.expr,meshExpr,signedExpr,Bracket.eval,σ]
    · linarith only [h₁,sarea_swap₁₂ (V a') (V b') (V c'),sarea_swap₁₂ (V a') (V b') (V u)]
    · linarith only [h₂,sarea_swap₁₂ (V a') (V b') (V c')]
    · linarith only [h₃,sarea_swap₁₂ (V a') (V b') (V c'),sarea_swap₁₂ (V b') (V c') (V y)]
    · linarith only [hk,sarea_cycle (V y) (V u) (V x)]

theorem Core.area_le_one (S : Core h c d f X Y Z P Q) {a b c : ℕ}
    (ha : a < 10) (hb : b < 10) (hc : c < 10) :
    sarea (V a) (V b) (V c) ≤ 1 :=
  S.lowerCore.area_le_one ha hb hc

theorem Core.mesh_checked (S : Core h c d f X Y Z P Q) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {l : MeshLabels} {sg : Bool} {index : ℕ}
    (hf : meshSlackOK tb l sg index = true) :
    0 ≤ (Factor.expr (.mesh l sg index)).eval (unitCoordinates z) :=
  S.lowerCore.mesh_checked ht hf


end
end Heilbronn.Ten.OneCorner.Pentagon
