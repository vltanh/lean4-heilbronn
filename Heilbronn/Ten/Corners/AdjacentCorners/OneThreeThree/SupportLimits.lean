module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.RightClearance

/-! The exact, unrounded scalar bounds defining each support box. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)

structure SupportLimits where
  b₀ : ℝ
  o : ℝ
  aMax : ℝ
  A : ℝ
  m : ℝ
  p : ℝ
  q : ℝ

def Cell.limits (cell : Cell) (ec : ECCut) : SupportLimits :=
  ⟨cell.cutBottom ec,cell.omegaFloor,cell.contactCap,cell.heightFactor,
    cell.bhgCost*σ,cell.bhcCost*σ,cell.bgcCost*σ⟩

namespace SupportLimits

variable (L : SupportLimits)

def W₀ : ℝ := 1-L.b₀
def P₀ : ℝ := L.aMax-L.b₀
def aMin : ℝ := L.b₀+L.p
def kMax : ℝ := L.A*(1-L.o/L.W₀)
def cMin : ℝ := L.b₀+L.o+L.m*(L.W₀-L.o)/L.o
def dMin : ℝ := L.m/L.P₀
def dMax : ℝ := 1-L.q/L.W₀
def jMin : ℝ := σ/L.P₀
def rMin : ℝ := L.b₀+L.W₀*L.jMin+σ
def rMax : ℝ := 1-σ/(1-L.dMin)
def jMaxLower : ℝ := L.dMax-L.jMin*(2-L.kMax/L.dMax)
def jMaxMiddle : ℝ := 1-2*L.jMin
def jMaxUpper : ℝ := 1-(σ/(1-L.aMin))*(1+(1-L.kMax)/(1-L.dMin))
def rMinUpper : ℝ := L.aMin+(σ/(1-L.dMin))*(1+(L.cMin-L.aMin)/(1-L.aMin))

structure Numeric : Prop where
  w : 0 < L.W₀
  r : 0 < L.P₀
  o : 0 < L.o
  A : 0 ≤ L.A
  m : 0 < L.m
  m_le_o : L.m ≤ L.o
  aMin : L.aMin < 1
  aMax : L.aMax < 1
  cMin : L.cMin ≤ 1
  kMax0 : 0 ≤ L.kMax
  kMax1 : L.kMax ≤ 1
  dMin : L.dMin < 1
  dMax : 0 < L.dMax
end SupportLimits

open SupportLimits

theorem numeric_limits (cell : Cell) (ec : ECCut) : (cell.limits ec).Numeric := by
  cases cell <;> cases ec <;> constructor <;>
    norm_num [Cell.limits,Cell.cutBottom,Cell.omegaFloor,Cell.contactCap,Cell.heightFactor,Cell.bhgCost,
      Cell.bhcCost,Cell.bgcCost,Cell.hgcCost,Cell.contactRoughCap,Cell.bFloor,
      W₀,P₀,aMin,kMax,cMin,dMin,dMax,jMin]

theorem lower_numeric (ec : ECCut) :
    let L := Cell.lower.limits ec
    L.jMin*L.kMax ≤ L.dMin^2 := by
  cases ec <;> norm_num [Cell.limits,Cell.cutBottom,Cell.bFloor,Cell.omegaFloor,Cell.contactCap,
    Cell.contactRoughCap,Cell.heightFactor,Cell.bhgCost,Cell.hgcCost,W₀,P₀,kMax,dMin,jMin]

theorem upper_numeric (ec : ECCut) :
    let L := Cell.upper.limits ec
    (σ/(1-L.dMin))*(1-L.cMin) ≤ (1-L.aMax)^2 ∧ L.aMax ≤ L.cMin := by
  cases ec <;> norm_num [Cell.limits,Cell.cutBottom,Cell.bFloor,Cell.omegaFloor,Cell.contactCap,
    Cell.contactRoughCap,Cell.bhgCost,Cell.hgcCost,W₀,P₀,cMin,dMin]

structure ActualLimits (F : Frame) (L : SupportLimits) : Prop where
  a : L.aMin ≤ F.H.1 ∧ F.H.1 ≤ L.aMax
  k : F.H.2 ≤ L.kMax
  c : L.cMin ≤ F.G.1
  dk : L.dMin ≤ F.G.2-F.H.2
  d : F.G.2 ≤ L.dMax
  j : L.jMin ≤ F.R.2
  r : L.rMin ≤ F.R.1 ∧ F.R.1 ≤ L.rMax

variable {F : Frame} {S : RightSupport F} {N : Normal S} {cell : Cell}

lemma numerical_div_change {a c : ℝ} (ha : 0 < a) : a*(1-c/a) = a-c := by
  field_simp [ha.ne']

theorem actual_limits (H : CellPlacement N cell) (ec : ECCut) (he : ec.holds F) :
    ActualLimits F (cell.limits ec) := by
  let L := cell.limits ec
  let w := 1-F.b
  have Lnum : L.Numeric := numeric_limits cell ec
  have w0 : 0 < w := sub_pos.mpr F.bottom_lt
  have cut := support_cut_bounds H ec he
  have bmin : L.b₀ ≤ F.b := cut.bottom
  have wmax : w ≤ L.W₀ := sub_le_sub_left bmin 1
  have cap := (contact_bounds H).contact
  have ar : L.aMin ≤ F.H.1 := by
    have h := (contact_gaps H).2.2.1
    change F.b+L.p ≤ F.H.1 at h
    unfold aMin
    linarith only [h,bmin]
  have gap : F.H.1-F.b ≤ L.P₀ := sub_le_sub cap bmin
  have k0 : 0 ≤ F.H.2 := (F.right_mem 0).2.2.1
  have d1 : F.G.2 ≤ 1 := (F.right_mem 1).2.2.2
  have j0 : 0 ≤ F.R.2 := (F.right_mem 2).2.2.1
  have j1 : F.R.2 ≤ 1 := (F.right_mem 2).2.2.2
  have r1 : F.R.1 ≤ 1 := (F.right_mem 2).2.1
  have hK := contact_height_bound H
  change w*F.H.2 ≤ L.A*(w-L.o) at hK
  have ht : F.H.2 ≤ L.A*(1-L.o/w) := by
    apply le_of_mul_le_mul_left _ w0
    rwa [mul_left_comm, numerical_div_change w0]
  have hdiv := div_le_div_of_nonneg_left Lnum.o.le w0 wmax
  have km : F.H.2 ≤ L.kMax :=
    ht.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hdiv 1) Lnum.A)
  have cm : L.cMin ≤ F.G.1 := by
    have h := upper_contact_lower H
    change F.b+L.o+L.m*(w-L.o)/L.o ≤ F.G.1 at h
    have t : 0 ≤ 1-L.m/L.o := sub_nonneg.mpr ((div_le_one Lnum.o).2 Lnum.m_le_o)
    have e : F.b+L.o+L.m*(w-L.o)/L.o - L.cMin = (F.b-L.b₀)*(1-L.m/L.o) := by
      unfold cMin W₀ w
      field_simp [Lnum.o.ne']
      ring
    exact (sub_nonneg.mp (e.symm ▸ mul_nonneg (sub_nonneg.mpr bmin) t)).trans h
  have dk : L.dMin ≤ F.G.2-F.H.2 := by
    rw [dMin,div_le_iff₀ Lnum.r]
    have h := (contact_gaps H).2.1
    change L.m ≤ (F.H.1-F.b)*(F.G.2-F.H.2) at h
    have p := mul_le_mul_of_nonneg_right gap (sub_nonneg.mpr (support_xy N).2.le)
    linarith only [h,p]
  have dl : L.dMin ≤ F.G.2 := by linarith only [dk,k0]
  have dm : F.G.2 ≤ L.dMax := by
    rw [dMax,le_sub_comm,div_le_iff₀ Lnum.w]
    have h := (contact_gaps H).2.2.2
    change L.q ≤ w*(1-F.G.2) at h
    have p := mul_le_mul_of_nonneg_right wmax (sub_nonneg.mpr d1)
    linarith only [h,p]
  have jmin : L.jMin ≤ F.R.2 := by
    rw [jMin,div_le_iff₀ Lnum.r]
    have p := mul_le_mul_of_nonneg_right gap j0
    have u := mul_nonneg k0 (sub_nonneg.mpr (show F.b ≤ F.R.1 from (F.right_x 2).le))
    linarith only [p,u,support_bhr_floor N]
  have rmin : L.rMin ≤ F.R.1 := by
    unfold rMin
    have p := mul_le_mul_of_nonneg_left jmin Lnum.w.le
    have v := mul_nonneg (sub_nonneg.mpr bmin) (sub_nonneg.mpr j1)
    have e := support_cbr_floor F
    dsimp only [W₀] at p ⊢
    linarith only [p,v,e]
  have rm : F.R.1 ≤ L.rMax := by
    rw [rMax,le_sub_comm,div_le_iff₀ (sub_pos.mpr Lnum.dMin)]
    have p := mul_le_mul_of_nonneg_right (sub_le_sub_left dl 1) (sub_nonneg.mpr r1)
    have G1 : F.G.1 ≤ 1 := (F.right_mem 1).2.1
    have r := mul_nonneg (sub_nonneg.mpr G1) (sub_nonneg.mpr j1)
    linarith only [support_gcr_floor N,p,r]
  exact ⟨⟨ar,cap⟩,km,cm,dk,dm,jmin,rmin,rm⟩

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
