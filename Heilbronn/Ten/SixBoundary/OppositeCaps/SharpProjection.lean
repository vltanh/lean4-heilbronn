module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.Mixed
public import Heilbronn.Ten.EightBoundary.SignChamber
public import Heilbronn.Ten.Construction

/-! Outward projection of the two exterior points in the sharp twelve-area chamber. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps

open EightBoundary
open Nine.SixBoundaryTwoSideUpper (octagonXY)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "P" => X 0
local notation "Q" => X 1
local notation "R" => X 2
local notation "S" => X 3
local notation "W" => sixConfig a h b c e f X
local notation "V" => octagonXY a h b c e f R S

/-- Projecting the actual right and left cap occupants excludes the prescribed
sign chamber at `Astar`. The proof needs no area bound on the other projected triangles. -/
theorem Placement.sharp_projection (p : Placement a h b c e f X)
    (hr : R.1 < 1) (hS : S.2 < 1) (hp : InOpenSquare P) (hq : InOpenSquare Q)
    (hARP : 0 < sarea (0,a) R P) (hBSP : sarea (b,0) S P < 0)
    (hCFQ : 0 < sarea (c,0) (f,1) Q) (hEHQ : 0 < sarea (1,e) (0,h) Q)
    (hA : 0 < sarea P Q (0,a)) (hB : sarea P Q (b,0) < 0)
    (hE : sarea P Q (1,e) < 0) (hF : 0 < sarea P Q (f,1))
    (hx : b ≤ P.1) (hy : a ≤ P.2) :
    minTriangleArea W < Astar := by
  let t := 2 * minTriangleArea W
  let T : Chamber := ⟨a,b,1-e,1-f,1-c,R.2,S.1,1-h,P.1,P.2,Q.1-P.1,Q.2-P.2⟩
  let Y := eightConfig a b c R.2 e f S.1 h P Q
  have hty : T.points = Y := by
    funext i
    fin_cases i <;> simp [T,Y,Chamber.points,eightConfig]
  obtain ⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,hg,hgf,hf⟩ := p.projected_budgets.1
  have hsquare (i : Fin 10) : Y i ∈ unitSquare := by
    fin_cases i
    · change (0,a) ∈ unitSquare
      exact ⟨by norm_num,by norm_num,ha.le,(hah.trans hh).le⟩
    · change (b,0) ∈ unitSquare
      exact ⟨hb.le,(hbc.trans hc).le,by norm_num,by norm_num⟩
    · change (c,0) ∈ unitSquare
      exact ⟨(hb.trans hbc).le,hc.le,by norm_num,by norm_num⟩
    · change (1,R.2) ∈ unitSquare
      exact ⟨by norm_num,by norm_num,hd.le,(hde.trans he).le⟩
    · change (1,e) ∈ unitSquare
      exact ⟨by norm_num,by norm_num,(hd.trans hde).le,he.le⟩
    · change (f,1) ∈ unitSquare
      exact ⟨(hg.trans hgf).le,hf.le,by norm_num,by norm_num⟩
    · change (S.1,1) ∈ unitSquare
      exact ⟨hg.le,(hgf.trans hf).le,by norm_num,by norm_num⟩
    · change (0,h) ∈ unitSquare
      exact ⟨by norm_num,by norm_num,(ha.trans hah).le,hh.le⟩
    · exact hp.mem
    · exact hq.mem
  obtain ⟨hxgap,hygap⟩ := p.corner_separation hA hB hE hF
  have hu : 0 < T.u := by dsimp [T]; linarith only [hxgap]
  have hv : 0 < T.v := by dsimp [T]; linarith only [hygap]
  have hord : T.Ordered := ⟨hty ▸ hsquare,
    by dsimp [T]; linarith only [hah],by dsimp [T]; linarith only [hbc],
    by dsimp [T]; linarith only [hde],by dsimp [T]; linarith only [hgf],hp.1,hp.2.2.1,
    by dsimp [T]; linarith only [hq.2.1],by dsimp [T]; linarith only [hq.2.2.2],hu.le,hv.le⟩
  have ht : 0 < t := mul_pos (by norm_num) ((by norm_num : (0:ℝ) < 93/2000).trans_le p.clearance)
  have hrow (i j k : Fin 10) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
      t ≤ |sarea (W i) (W j) (W k)| :=
    two_le_abs (area_of_le_min le_rfl i j k hij hjk hki.symm)
  have hpos (i j k : Fin 10) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
      (hsg : 0 < sarea (W i) (W j) (W k)) : t ≤ sarea (W i) (W j) (W k) := by
    simpa only [abs_of_pos hsg] using hrow i j k hij hjk hki
  have hneg (i j k : Fin 10) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
      (hsg : sarea (W i) (W j) (W k) < 0) : t ≤ -sarea (W i) (W j) (W k) := by
    simpa only [abs_of_neg hsg] using hrow i j k hij hjk hki
  have habd : t ≤ sarea (0,a) S (0,h) :=
    hpos 0 9 1 (by decide) (by decide) (by decide) (p.convex 0 6 7 (by decide) (by decide))
  have hbcr : t ≤ sarea (b,0) (c,0) R :=
    hpos 2 3 8 (by decide) (by decide) (by decide) (p.convex 1 2 3 (by decide) (by decide))
  have hcre : t ≤ sarea (c,0) R (1,e) :=
    hpos 3 8 4 (by decide) (by decide) (by decide) (p.convex 2 3 4 (by decide) (by decide))
  have hfsh : t ≤ sarea (f,1) S (0,h) :=
    hpos 5 9 1 (by decide) (by decide) (by decide) (p.convex 5 6 7 (by decide) (by decide))
  have harp : t ≤ sarea (0,a) R P := hpos 0 8 6 (by decide) (by decide) (by decide) hARP
  have hbsp : t ≤ -sarea (b,0) S P := hneg 2 9 6 (by decide) (by decide) (by decide) hBSP
  have hcfq : t ≤ sarea (c,0) (f,1) Q := hpos 3 5 7 (by decide) (by decide) (by decide) hCFQ
  have hehq : t ≤ sarea (1,e) (0,h) Q := hpos 4 1 7 (by decide) (by decide) (by decide) hEHQ
  have hapq : t ≤ sarea (0,a) P Q :=
    hpos 0 6 7 (by decide) (by decide) (by decide) (by
      change 0 < sarea (0,a) P Q
      rwa [← sarea_cycle (0,a) P Q])
  have hbpq : t ≤ -sarea (b,0) P Q :=
    hneg 2 6 7 (by decide) (by decide) (by decide) (by
      change sarea (b,0) P Q < 0
      rwa [← sarea_cycle (b,0) P Q])
  have hepq : t ≤ -sarea (1,e) P Q :=
    hneg 4 6 7 (by decide) (by decide) (by decide) (by
      change sarea (1,e) P Q < 0
      rwa [← sarea_cycle (1,e) P Q])
  have hfpq : t ≤ sarea (f,1) P Q :=
    hpos 5 6 7 (by decide) (by decide) (by decide) (by
      change 0 < sarea (f,1) P Q
      rwa [← sarea_cycle (f,1) P Q])
  have hdelta : 0 ≤ 1-R.1 := (sub_pos.mpr hr).le
  have heps : 0 ≤ 1-S.2 := (sub_pos.mpr hS).le
  have hgain : t < sarea (c,0) (1,R.2) (1,e) := by
    unfold sarea at hcre ⊢
    nlinarith only [hcre,mul_pos (sub_pos.mpr hr) (hd.trans hde)]
  have hc : T.Clearances t := by
    constructor <;> rw [hty]
    · change t ≤ sarea (0,a) (S.1,1) (0,h)
      unfold sarea at habd ⊢
      linarith only [habd]
    · change t ≤ sarea (b,0) (c,0) (1,R.2)
      unfold sarea at hbcr ⊢
      linarith only [hbcr]
    · exact hgain.le
    · change t ≤ sarea (f,1) (S.1,1) (0,h)
      unfold sarea at hfsh ⊢
      nlinarith only [hfsh,mul_nonneg heps (hg.trans hgf).le]
    · change t ≤ sarea (0,a) (1,R.2) P
      unfold sarea at harp ⊢
      nlinarith only [harp,mul_nonneg hdelta (sub_nonneg.mpr hy)]
    · change t ≤ -sarea (b,0) (S.1,1) P
      unfold sarea at hbsp ⊢
      nlinarith only [hbsp,mul_nonneg heps (sub_nonneg.mpr hx)]
    · exact hcfq
    · exact hehq
    · exact hapq
    · exact hbpq
    · exact hepq
    · exact hfpq
  obtain ⟨hbnd,heq⟩ := T.bound_of_clearances hord hu hv ht hc
  have hlt : t < 2*Astar := lt_of_le_of_ne hbnd (fun ht' => by
    have hz := Construction.sarea_activeTriangles 10
    change sarea (optimalConfiguration 2) (optimalConfiguration 3) (optimalConfiguration 4) = 2*Astar at hz
    rw [← heq ht',hty] at hz
    change sarea (c,0) (1,R.2) (1,e) = 2*Astar at hz
    linarith only [hz,hgain,ht'])
  dsimp [t] at hlt
  linarith only [hlt]

/-- The sharp terminal in the AB/EF chart, on the first closed coordinate region. -/
theorem MixedPlacement.abef_projection_excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hARP : 0 < sarea (0,a) (X 2) (X 0)) (hBSP : sarea (b,0) (X 3) (X 0) < 0)
    (hCFQ : 0 < sarea (c,0) (f,1) (X 1)) (hEHQ : 0 < sarea (1,e) (0,h) (X 1))
    (hx : b ≤ (X 0).1) (hy : a ≤ (X 0).2) : False := by
  have hA : 0 < sarea (X 0) (X 1) (0,a) := hc.start_pos
  have hB : sarea (X 0) (X 1) (b,0) < 0 := hc.start_next_neg
  have hE : sarea (X 0) (X 1) (1,e) < 0 := hc.finish_neg
  have hF : 0 < sarea (X 0) (X 1) (f,1) := hc.finish_next_pos
  exact (p.sharp_projection (p.interior 2).2.1 (p.interior 3).2.2.2
    (p.interior 0) (p.interior 1) hARP hBSP hCFQ hEHQ hA hB hE hF hx hy).not_ge p.competitive

end Heilbronn.Ten.SixBoundary.OppositeCaps
