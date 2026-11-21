module

public import Heilbronn.Ten.OneCorner.TopTriple.Chambers
public import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry

/-! The initial physical boxes for the shared nine-point proof and the lower-point residual. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open TwoLowerSideTop (coordinates physicalPoint)
open Cert IntervalCertificate
open SidePairOppositeCentral (anchorSigns central_caps)

local notation "s" => (93/1000 : ℝ)

def coarseBox (ch : Chamber) (lower : Bool) : Box :=
  let t : ℚ := 93/1000
  let b := 1-ch.rate*t/(1-t)
  let m := t+t/(1-t)
  let l := if lower then max (3*t) (t/b) else t/b
  let u := if lower then 1-2*t else 1-t
  [(l,1),(l,1),(t,b),(t,b),(t,u),(t,u),(t,1-t),(t,1-t),
    (m,1),(m,1),(m,1),(m,1),(m,1),(m,1)]

/-- The nine-point rows reserve two unused coordinates for the tenth point. -/
def tableCoordinates (lower : Bool) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  if !lower && (i == 4 || i == 5) then 1/2 else x i

section

variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)
local notation "x" => coordinates h c d f Y Z P Q R
local notation "W" => (![Y,Z,P,Q,R] : Fin 5 → Point)

theorem Frame.legs (S : Frame h c d f Y Z P Q R) (i : Fin 5) :
    s ≤ h*(W i).1 ∧ s ≤ c*(W i).2 :=
  coord_clearance S.anchors S.square S.clearance i

theorem Frame.leg_signs (S : Frame h c d f Y Z P Q R) (i : Fin 5) :
    sarea O H (W i) < 0 ∧ 0 < sarea O C (W i) := by
  obtain ⟨hl,hr⟩ := S.legs i
  constructor <;> simp only [sarea] <;> norm_num <;> linarith only [hl,hr]

theorem Frame.coordinate_lowers (S : Frame h c d f Y Z P Q R) (i : Fin 5) :
    s ≤ (W i).1 ∧ s ≤ (W i).2 := by
  have hi := S.square i
  obtain ⟨hh,hc⟩ := S.legs i
  constructor
  · linarith only [hh,mul_le_mul_of_nonneg_right S.anchors.2.2.1.le hi.1]
  · linarith only [hc,mul_le_mul_of_nonneg_right S.anchors.2.2.2.2.2.le hi.2.2.1]

theorem Frame.central_upper (S : Frame h c d f Y Z P Q R) (i : Fin 5)
    (hi : i = 0 ∨ i = 1) (hT : InCell h c d f (W i) .central) :
    (W i).1 ≤ 1-s ∧ (W i).2 ≤ 1-s := by
  have e {T : Point} (hu : T ∈ unitSquare) (hcd : s ≤ sarea C D T) (hdf : s ≤ sarea D F T)
      (hfh : s ≤ sarea F H T) : T.1 ≤ 1-s ∧ T.2 ≤ 1-s := by
    rw [sarea_swap₁₂ H F] at hfh
    have hs := central_caps S.anchors hu hcd hdf hfh
    constructor <;> linarith only [hs.1,hs.2]
  rcases hi with rfl | rfl
  · exact e (S.square 0) (S.area_floor 2 3 5 (positive := hT.2.1))
      (S.area_floor 3 4 5 (positive := hT.2.2.1)) (S.area_floor 4 1 5 (positive := hT.2.2.2))
  · exact e (S.square 1) (S.area_floor 2 3 6 (positive := hT.2.1))
      (S.area_floor 3 4 6 (positive := hT.2.2.1)) (S.area_floor 4 1 6 (positive := hT.2.2.2))

theorem Frame.lower_costs (S : Frame h c d f Y Z P Q R) (hy : InCell h c d f Y .lower) :
    3*s ≤ h ∧ 3*s ≤ c ∧ Y.1 ≤ 1-2*s ∧ Y.2 ≤ 1-2*s ∧ Y.1+Y.2 ≤ 1-s := by
  have hcy : s ≤ sarea C H Y := S.area_floor 2 1 5 (positive := hy.2.1)
  obtain ⟨hx,hy⟩ := S.legs 0
  change s ≤ h*Y.1 at hx
  change s ≤ c*Y.2 at hy
  obtain ⟨hd,hdh,hh,hf,hfc,hc⟩ := S.anchors
  have hh₀ := hd.trans_le hdh
  have hc₀ := hf.trans_le hfc
  have hcY : s ≤ h*c-h*Y.1-c*Y.2 := by
    dsimp [sarea] at hcy
    linarith only [hcy]
  have capH : h*c ≤ h := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hc.le hh₀.le
  have capC : h*c ≤ c := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hh.le hc₀.le
  have cost : 3*s ≤ h*c := by linarith only [hx,hy,hcY]
  have eq : h*c*(1-Y.1-Y.2) - (h*c-h*Y.1-c*Y.2) = h*(1-c)*Y.1+c*(1-h)*Y.2 := by ring
  have hs : Y ∈ unitSquare := S.square 0
  have right : s ≤ h*c*(1-Y.1-Y.2) := by
    linarith only [hcY,eq,mul_nonneg (mul_nonneg hh₀.le (sub_nonneg.mpr hc.le)) hs.1,
      mul_nonneg (mul_nonneg hc₀.le (sub_nonneg.mpr hh.le)) hs.2.2.1]
  have nonneg : 0 ≤ 1-Y.1-Y.2 :=
    nonneg_of_mul_nonneg_right ((by norm_num : 0 ≤ s).trans right) (mul_pos hh₀ hc₀)
  have sum : Y.1+Y.2 ≤ 1-s := by
    have hle := mul_le_mul_of_nonneg_right (capH.trans hh.le) nonneg
    linarith only [right,hle]
  have xy : s ≤ Y.1 ∧ s ≤ Y.2 := S.coordinate_lowers 0
  exact ⟨by linarith only [capH,cost],by linarith only [capC,cost],
    by linarith only [sum,xy.2],by linarith only [sum,xy.1],sum⟩

theorem Frame.contact_bounds (S : Frame h c d f Y Z P Q R) {τ b : ℝ}
    (ht : τ ≤ (1-d)*(1-f)) (hb : b = 1-τ/(1-s)) (hb₀ : 0 < b) :
    s ≤ d ∧ d ≤ b ∧ s ≤ f ∧ f ≤ b ∧ s/b ≤ h ∧ s/b ≤ c := by
  obtain ⟨hd,hdh,hh,hf,hfc,hc⟩ := S.anchors
  have ⟨hd₀,hf₀,_,_⟩ := exterior_anchor_bounds S.anchors S.clearance
  have cd : s ≤ c*d := by
    have a : s ≤ sarea O C D := S.area_floor 0 2 3 (positive := (anchorSigns S.anchors).ocd)
    simpa [sarea] using a
  have hf' : s ≤ h*f := by
    have a : s ≤ sarea O F H := S.area_floor 0 4 1 (positive := by
      change 0 < sarea O F H
      rw [sarea_swap₂₃ O H F]
      exact neg_pos.mpr (anchorSigns S.anchors).ohf)
    simpa [sarea,mul_comm] using a
  have d₁ : d ≤ b := by
    have up := mul_le_mul_of_nonneg_left (sub_le_sub_left hf₀ 1) (sub_nonneg.mpr (hdh.trans hh.le))
    rw [hb,le_sub_comm,div_le_iff₀ (by norm_num : 0 < 1-s)]
    linarith only [ht,up]
  have f₁ : f ≤ b := by
    have up := mul_le_mul_of_nonneg_right (sub_le_sub_left hd₀ 1) (sub_nonneg.mpr (hfc.trans hc.le))
    rw [hb,le_sub_comm,div_le_iff₀ (by norm_num : 0 < 1-s)]
    nlinarith only [ht,up]
  refine ⟨hd₀,d₁,hf₀,f₁,?_,?_⟩
  · rw [div_le_iff₀ hb₀]
    exact hf'.trans (mul_le_mul_of_nonneg_left f₁ (hd.trans_le hdh).le)
  · rw [div_le_iff₀ hb₀]
    exact cd.trans (mul_le_mul_of_nonneg_left d₁ (hf.trans_le hfc).le)

theorem Frame.top_lower (S : Frame h c d f Y Z P Q R) (i : Fin 5)
    (hi : i = 2 ∨ i = 3 ∨ i = 4) (ht : InCell h c d f (W i) .top) :
    s+s/(1-s) ≤ (W i).1 ∧ s+s/(1-s) ≤ (W i).2 := by
  let T := W i
  have hT : T ∈ unitSquare := S.square i
  have hDF : s ≤ sarea D T F := by
    have pos : 0 < sarea D T F := by rw [sarea_swap₂₃]; exact neg_pos.mpr ht
    rcases hi with rfl | rfl | rfl
    · exact S.area_floor 3 7 4 (positive := pos)
    · exact S.area_floor 3 8 4 (positive := pos)
    · exact S.area_floor 3 9 4 (positive := pos)
  obtain ⟨hd₀,hf₀,_,_⟩ := exterior_anchor_bounds S.anchors S.clearance
  obtain ⟨tx,ty⟩ := TopPair.top_position S.anchors hT ht
  have ex : sarea D T F = (1-d)*(T.1-f)-(1-f)*(1-T.2) := by dsimp [sarea]; ring
  have ey : sarea D T F = (1-f)*(T.2-d)-(1-d)*(1-T.1) := by dsimp [sarea]; ring
  have hd : d ≤ 1 := S.anchors.2.1.trans S.anchors.2.2.1.le
  have hf : f ≤ 1 := S.anchors.2.2.2.2.1.trans S.anchors.2.2.2.2.2.le
  change f < T.1 at tx
  change d < T.2 at ty
  change s+s/(1-s) ≤ T.1 ∧ s+s/(1-s) ≤ T.2
  constructor
  · apply (le_sub_iff_add_le').mp
    rw [div_le_iff₀ (by norm_num : 0 < 1-s)]
    have tc := mul_le_mul_of_nonneg_right (sub_le_sub_left hd₀ 1) (sub_nonneg.mpr tx.le)
    have tm := mul_le_mul_of_nonneg_left (sub_le_sub_left hf₀ T.1) (by norm_num : 0 ≤ 1-s)
    nlinarith only [hDF,ex,tc,tm,mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hT.2.2.2)]
  · apply (le_sub_iff_add_le').mp
    rw [div_le_iff₀ (by norm_num : 0 < 1-s)]
    have tc := mul_le_mul_of_nonneg_right (sub_le_sub_left hf₀ 1) (sub_nonneg.mpr ty.le)
    have tm := mul_le_mul_of_nonneg_left (sub_le_sub_left hd₀ T.2) (by norm_num : 0 ≤ 1-s)
    nlinarith only [hDF,ey,tc,tm,mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hT.2.1)]

theorem Frame.coarse_box (S : Frame h c d f Y Z P Q R) {ch : Chamber}
    (hw : WordHolds ch.bits f P Q R) (lower : Bool)
    (hy : lower = true → InCell h c d f Y .lower) :
    (coarseBox ch lower).Holds (tableCoordinates lower x) := by
  let b : ℝ := 1-(ch.rate : ℝ)*s/(1-s)
  have bpos : 0 < b := by cases ch <;> norm_num [b,Chamber.rate]
  obtain ⟨dl,du,fl,fu,hl,cl⟩ := S.contact_bounds (b := b) (S.chamber_cost hw) rfl bpos
  obtain ⟨zl,wl⟩ : s ≤ Z.1 ∧ s ≤ Z.2 := S.coordinate_lowers 1
  obtain ⟨zu,wu⟩ : Z.1 ≤ 1-s ∧ Z.2 ≤ 1-s := S.central_upper 1 (.inr rfl) S.centralZ
  obtain ⟨pl,ql⟩ : s+s/(1-s) ≤ P.1 ∧ s+s/(1-s) ≤ P.2 := S.top_lower 2 (.inl rfl) S.topP
  obtain ⟨rl,tl⟩ : s+s/(1-s) ≤ Q.1 ∧ s+s/(1-s) ≤ Q.2 := S.top_lower 3 (.inr (.inl rfl)) S.topQ
  obtain ⟨jl,kl⟩ : s+s/(1-s) ≤ R.1 ∧ s+s/(1-s) ≤ R.2 := S.top_lower 4 (.inr (.inr rfl)) S.topR
  have ps : P ∈ unitSquare := S.square 2
  have qs : Q ∈ unitSquare := S.square 3
  have rs : R ∈ unitSquare := S.square 4
  have hh := S.anchors.2.2.1.le
  have hc := S.anchors.2.2.2.2.2.le
  have bottom {a : ℝ} (hb : s/b ≤ a) (hc : lower = true → 3*s ≤ a) :
      ((if lower then max (3*(93/1000 : ℚ)) ((93/1000)/(1-ch.rate*(93/1000)/(1-93/1000)))
        else (93/1000)/(1-ch.rate*(93/1000)/(1-93/1000)) : ℚ) : ℝ) ≤ a := by
    cases lower
    · simpa [b] using hb
    · simpa [b,Rat.cast_max] using max_le (hc rfl) hb
  have ybounds (i : ℕ) (hi : i = 4 ∨ i = 5) :
      s ≤ tableCoordinates lower x i ∧
        tableCoordinates lower x i ≤ (if lower then 1-2*s else 1-s) := by
    cases lower
    · rcases hi with rfl | rfl <;> norm_num [tableCoordinates]
    · have yl : s ≤ Y.1 ∧ s ≤ Y.2 := S.coordinate_lowers 0
      have yu := S.lower_costs (hy rfl)
      rcases hi with rfl | rfl
      · simpa [tableCoordinates,coordinates] using ⟨yl.1,yu.2.2.1⟩
      · simpa [tableCoordinates,coordinates] using ⟨yl.2,yu.2.2.2.1⟩
  have hu := bottom hl (fun ht => (S.lower_costs (hy ht)).1)
  have cu := bottom cl (fun ht => (S.lower_costs (hy ht)).2.1)
  intro i
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|i
  all_goals
    simp [coarseBox,Box.lower,Box.upper,coordinates,tableCoordinates,b] at *
  · exact ⟨hu,hh⟩
  · exact ⟨cu,hc⟩
  · exact ⟨dl,du⟩
  · exact ⟨fl,fu⟩
  · cases lower <;> simpa using ybounds.1
  · cases lower <;> simpa using ybounds.2
  · exact ⟨zl,zu⟩
  · exact ⟨wl,wu⟩
  · exact ⟨pl,ps.2.1⟩
  · exact ⟨ql,ps.2.2.2⟩
  · exact ⟨rl,qs.2.1⟩
  · exact ⟨tl,qs.2.2.2⟩
  · exact ⟨jl,rs.2.1⟩
  · exact ⟨kl,rs.2.2.2⟩

end

end Heilbronn.Ten.OneCorner.TopTriple
