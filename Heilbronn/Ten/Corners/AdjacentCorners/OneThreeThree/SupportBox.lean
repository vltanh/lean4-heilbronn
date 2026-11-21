module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportBoxData
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportExtrema
public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.CertificateBox

/-! Realization of the printed rational boxes by the actual coordinates. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Cert Cert.Expr Cover
open OneTwoFour.CertificateBox (scale scale_mem)
open SupportLimits

local notation "σ" => ((93 : ℝ) / 1000)

def SupportBox.rBottom (cell : Cell) (L : SupportLimits) : ℝ :=
  if cell == .upper then L.rMinUpper else L.rMin

def SupportBox.jTop (cell : Cell) (L : SupportLimits) : ℝ :=
  match cell with
  | .lower => L.jMaxLower
  | .middle => L.jMaxMiddle
  | .upper => L.jMaxUpper

def SupportBox.unrounded (cell : Cell) (ec : ECCut) : Fin 14 → ℝ × ℝ :=
  let L := cell.limits ec
  let b₀ := L.b₀
  let b₁ := 1-L.o
  ![(b₀,b₁), (cell.cutLeft ec,cell.cutLeftCap ec), (L.aMin,L.aMax), (0,L.kMax),
    (L.cMin,1), (L.dMin,L.dMax), (3*σ+3*b₀*σ,1-4*σ+3*b₁*σ), (4*σ,1-3*σ),
    (3*σ+b₀*σ,1-4*σ+b₁*σ), (730/1000,1-σ), (σ+3*b₀*σ,1-6*σ+3*b₁*σ),
    (4*σ,1-3*σ),(rBottom cell L,L.rMax),(L.jMin,jTop cell L)]

def supportRaw (F : Frame) : Fin 14 → ℝ :=
  ![F.b, F.l, F.H.1, F.H.2, F.G.1, F.G.2, F.X.1, F.X.2,
    F.Y.1, F.Y.2, F.Z.1, F.Z.2, F.R.1, F.R.2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem SupportBox.outward (cell : Cell) (ec : ECCut) (key : ec = .zero → cell = .middle)
    (i : Fin 14) :
    (bounds cell ec i).1 ≤ (unrounded cell ec i).1 ∧
      (unrounded cell ec i).2 ≤ (bounds cell ec i).2 := by
  cases cell <;> cases ec
  all_goals try (have e := key rfl; contradiction)
  all_goals
    fin_cases i <;>
    norm_num [bounds,unrounded,rBottom,jTop,Cell.limits,Cell.cutBottom,Cell.cutLeft,Cell.cutLeftCap,
      Cell.omegaFloor,Cell.contactCap,Cell.heightFactor,Cell.bhgCost,Cell.bhcCost,Cell.bgcCost,
      Cell.hgcCost,Cell.contactRoughCap,Cell.bFloor,Cell.leftFloor,Cell.leftCap,BEq.beq,
      W₀,P₀,aMin,kMax,cMin,dMin,dMax,jMin,rMin,rMax,jMaxLower,jMaxMiddle,jMaxUpper,rMinUpper]

theorem SupportBox.width (cell : Cell) (ec : ECCut) (i : Fin 14) :
    (bounds cell ec i).1 < (bounds cell ec i).2 := by
  cases cell <;> cases ec <;> fin_cases i <;> norm_num [bounds]

variable {F : Frame} {S : RightSupport F} {N : Normal S} {cell : Cell}

theorem SupportBox.unrounded_sound (H : CellPlacement N cell) (ec : ECCut) (he : ec.holds F) :
    ∀ i : Fin 14, (unrounded cell ec i).1 ≤ supportRaw F i ∧ supportRaw F i ≤ (unrounded cell ec i).2 := by
  have lim := actual_limits H ec he
  have cuts := support_cut_bounds H ec he
  have hb := support_b_cap H
  have m := central_bounds F
  have k0 : 0 ≤ F.H.2 := (F.right_mem 0).2.2.1
  have c1 : F.G.1 ≤ 1 := (F.right_mem 1).2.1
  have dmin : (cell.limits ec).dMin ≤ F.G.2 := by linarith only [lim.dk,k0]
  have rlo : rBottom cell (cell.limits ec) ≤ F.R.1 := by
    cases cell
    · exact lim.r.1
    · exact lim.r.1
    · exact support_r_upper_box H ec he
  have jhi : F.R.2 ≤ jTop cell (cell.limits ec) := by
    cases cell
    · exact support_j_lower_box H ec he
    · exact support_j_middle_box H ec he
    · exact support_j_upper_box H ec he
  have b₀ : (cell.limits ec).b₀ ≤ F.b := cuts.bottom
  have b₁ : F.b ≤ 1-(cell.limits ec).o := hb.le
  intro i
  fin_cases i
  · exact ⟨b₀,b₁⟩
  · exact ⟨cuts.left,cuts.left_cap⟩
  · exact lim.a
  · exact ⟨k0,lim.k⟩
  · exact ⟨lim.c,c1⟩
  · exact ⟨dmin,lim.d⟩
  · change 3*σ+3*(cell.limits ec).b₀*σ ≤ F.X.1 ∧ F.X.1 ≤ 1-4*σ+3*(1-(cell.limits ec).o)*σ
    exact ⟨by linarith only [m.x_x.1,b₀],by linarith only [m.x_x.2,b₁]⟩
  · exact m.x_y
  · change 3*σ+(cell.limits ec).b₀*σ ≤ F.Y.1 ∧ F.Y.1 ≤ 1-4*σ+(1-(cell.limits ec).o)*σ
    exact ⟨by linarith only [m.y_x.1,b₀],by linarith only [m.y_x.2,b₁]⟩
  · change 730/1000 ≤ F.Y.2 ∧ F.Y.2 ≤ 1-σ
    exact ⟨by linarith only [m.y_y.1],m.y_y.2⟩
  · change σ+3*(cell.limits ec).b₀*σ ≤ F.Z.1 ∧ F.Z.1 ≤ 1-6*σ+3*(1-(cell.limits ec).o)*σ
    exact ⟨by linarith only [m.z_x.1,b₀],by linarith only [m.z_x.2,b₁]⟩
  · exact m.z_y
  · exact ⟨rlo,lim.r.2⟩
  · exact ⟨lim.j,jhi⟩

theorem SupportBox.sound (H : CellPlacement N cell) (ec : ECCut) (he : ec.holds F) (i : Fin 14) :
    (bounds cell ec i).1 ≤ supportRaw F i ∧ supportRaw F i ≤ (bounds cell ec i).2 := by
  have h := unrounded_sound H ec he i
  have r := outward cell ec (support_cut_bounds H ec he).key i
  exact ⟨r.1.trans h.1,h.2.trans r.2⟩

def supportCoord (cell : Cell) (ec : ECCut) : Fin 14 → Expr := OneTwoFour.CertificateBox.coord (SupportBox.bounds cell ec)

def SupportBox.pointFin (cell : Cell) (ec : ECCut) : Fin 10 → Expr × Expr :=
  let c := supportCoord cell ec
  ![(0,1),(0,c 1),(c 0,0),(c 2,c 3),(c 4,c 5),(1,1),(c 6,c 7),(c 8,c 9),(c 10,c 11),(c 12,c 13)]

def SupportBox.point (cell : Cell) (ec : ECCut) (i : ℕ) : Expr × Expr :=
  pointFin cell ec (Fin.ofNat 10 i)

def SupportBox.z (cell : Cell) (ec : ECCut) (F : Frame) : ℕ → ℝ := scale (bounds cell ec) (supportRaw F)

theorem supportCoord_eval (cell : Cell) (ec : ECCut) (F : Frame) (i : Fin 14) :
    (supportCoord cell ec i).eval (SupportBox.z cell ec F) = supportRaw F i :=
  OneTwoFour.CertificateBox.eval_coord (SupportBox.bounds cell ec) (supportRaw F) (SupportBox.width cell ec) i

private theorem SupportBox.pointFin_eval (cell : Cell) (ec : ECCut) (F : Frame) (j : Fin 10) :
    ((pointFin cell ec j).1.eval (z cell ec F), (pointFin cell ec j).2.eval (z cell ec F)) = F.proofConfig j := by
  fin_cases j <;> ext <;> norm_num [pointFin, supportCoord_eval, supportRaw,
    Frame.proofConfig, proofOrder, Frame.vertices, configuration, Frame.D, Frame.E, Frame.B, Frame.C,
    Frame.H, Frame.G, Frame.R, Frame.X, Frame.Y, Frame.Z,
    Nine.TypeII.ptD, Nine.TypeII.ptE, Nine.TypeII.ptB, Nine.TypeII.ptC] <;> rfl

theorem SupportBox.point_eval (cell : Cell) (ec : ECCut) (F : Frame) (i : ℕ) :
    ptEval (z cell ec F) (point cell ec) i = F.cloud i :=
  pointFin_eval cell ec F (Fin.ofNat 10 i)

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
