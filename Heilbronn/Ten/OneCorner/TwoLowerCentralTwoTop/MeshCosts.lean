module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.Mesh
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.BoundFactors
public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.SharedFactors
public import Heilbronn.Ten.OneCorner.Pentagon.MeshCosts

/-! Determinant costs of the seven-face repeated meshes. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop

open Pentagon (MeshLabels labelsOK_sound atLabels mesh_bounds σ)
open CentralPairThreeCaps (signedExpr signedExpr_eval)
open TwoLowerBothSides (meshOK)
open LowerCentralSidePair (Domain)
open Cover SignTrace Cert Expr

def meshExpr : MeshLabels → Bool → ℕ → Expr
  | (a,b,c,y,z,x), sg, i =>
    let w := signedExpr (a,b,c) (!sg)
    match i with
    | 0 => w + signedExpr (a,b,z) sg-k ((3927/500)*σ)
    | 1 => w - signedExpr (a,c,x) sg-k ((3927/500)*σ)
    | 2 => w + signedExpr (b,c,y) sg-k ((3927/500)*σ)
    | 3 => k ((8/5)*σ)-signedExpr (y,z,x) sg
    | _ => signedExpr (b,y,z) (!sg)+signedExpr (a,z,x) (!sg)+
        signedExpr (c,y,x) sg-k ((2427/500)*σ)

section
variable {z : ℕ → ℝ}
local notation "V" => TwoLowerSideTop.physicalPoint z
private theorem area_le_one (S : Domain V) {a b c : ℕ}
    (ha : a < 10) (hb : b < 10) (hc : c < 10) :
    sarea (V a) (V b) (V c) ≤ 1 := by
  have h := Nine.CornerFamilies.triangleArea_le_half_of_mem_unitSquare (V a) (V b) (V c)
    (S.square_physical ⟨a,ha⟩) (S.square_physical ⟨b,hb⟩)
    (S.square_physical ⟨c,hc⟩)
  rw [triangleArea_eq] at h
  linarith only [h,le_abs_self (sarea (V a) (V b) (V c))]

theorem mesh_factor (S : Domain V) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {l : MeshLabels} {sg : Bool} {j : ℕ}
    (hc : meshOK tb l sg = true) (hj : j ≤ 4) : 0 ≤ (meshExpr l sg j).eval z := by
  rcases l with ⟨a,b,c,y,u,x⟩
  have hh := S.mesh_labelled ht hc
  have hIdx : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  cases sg
  · obtain ⟨hL,hp,hmesh⟩ := hh
    obtain ⟨hLt,hnd⟩ := labelsOK_sound hL
    have hm := S.selection [c,a,b,u,y,x] (by simp) hLt hnd
    have e : atLabels V [c,a,b,u,y,x] = ![V c,V a,V b,V u,V y,V x] := by
      funext i; fin_cases i <;> rfl
    rw [e] at hm
    obtain ⟨h₀,h₁,h₂,h₃,_,hk⟩ := mesh_bounds hp
      (area_le_one S (hLt _ (by simp)) (hLt _ (by simp)) (hLt _ (by simp))) hmesh hm
    rcases hIdx with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [meshExpr,signedExpr_eval,Bracket.eval,sgArea,σ]
    · linarith only [h₂,sarea_cycle (V b) (V c) (V a),sarea_cycle (V a) (V b) (V c)]
    · linarith only [h₁,sarea_cycle (V b) (V c) (V a),sarea_cycle (V a) (V b) (V c),
        sarea_swap₁₂ (V a) (V c) (V x)]
    · linarith only [h₃,sarea_cycle (V b) (V c) (V a),sarea_cycle (V a) (V b) (V c)]
    · linarith only [hk,sarea_swap₁₃ (V y) (V u) (V x)]
    · linarith only [h₀,sarea_swap₂₃ (V c) (V y) (V x)]
  · obtain ⟨hL,hp,hmesh⟩ := hh
    obtain ⟨hLt,hnd⟩ := labelsOK_sound hL
    have hm := S.selection [b,a,c,x,y,u] (by simp) hLt hnd
    have e : atLabels V [b,a,c,x,y,u] = ![V b,V a,V c,V x,V y,V u] := by
      funext i; fin_cases i <;> rfl
    rw [e] at hm
    obtain ⟨h₀,h₁,h₂,h₃,_,hk⟩ := mesh_bounds hp
      (area_le_one S (hLt _ (by simp)) (hLt _ (by simp)) (hLt _ (by simp))) hmesh hm
    rcases hIdx with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [meshExpr,signedExpr_eval,Bracket.eval,sgArea,σ]
    · linarith only [h₁,sarea_swap₁₂ (V a) (V b) (V c),sarea_swap₁₂ (V a) (V b) (V u)]
    · linarith only [h₂,sarea_swap₁₂ (V a) (V b) (V c)]
    · linarith only [h₃,sarea_swap₁₂ (V a) (V b) (V c),sarea_swap₁₂ (V b) (V c) (V y)]
    · linarith only [hk,sarea_cycle (V y) (V u) (V x)]
    · linarith only [h₀,sarea_swap₂₃ (V b) (V y) (V u),sarea_swap₂₃ (V a) (V u) (V x)]

end

end Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop
