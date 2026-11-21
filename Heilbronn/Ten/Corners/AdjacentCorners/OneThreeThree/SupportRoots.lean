module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportInitial

/-! Exhaustive DH and DF ray cuts for the actual right quadrilateral. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Cover SignTrace Nine.TypeII

variable {F : Frame} {S : RightSupport F} {N : Normal S} {cell : Cell}

theorem d_h_g (N : Normal S) : 0 < sarea F.D F.H F.G :=
  (sarea_cycle F.D F.H F.G) ▸ HG_D N

theorem d_ray_transfer (N : Normal S) {U : Point} (hy : U.2 ≤ 1)
    (h : 0 < sarea F.D F.G U) : 0 < sarea F.D F.H U := by
  have ident : (1-F.G.2)*sarea F.D F.H U =
      (1-U.2)*sarea F.D F.H F.G + (1-F.H.2)*sarea F.D F.G U := by
    unfold Frame.D ptD sarea
    ring
  have g : F.G.2 ≤ 1 := (F.right_mem 1).2.2.2
  have hp : F.H.2 < 1 := F.dc_actual 7
  exact pos_of_mul_pos_right (ident ▸ add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr hy) (d_h_g N).le) (mul_pos (sub_pos.mpr hp) h))
    (sub_nonneg.mpr g)

def rayLabel (i : Fin 3) : ℕ := ![7,6,8] i

theorem rayLabel_fact (F : Frame) {target : ℕ} {cut : Fin 4}
    (h : AllHold (SFact.Holds F.cloud) (drFacts target cut)) (i : Fin 3) :
    OrientHolds (decide (i.val < cut.val)) ((Bracket.eval F.cloud) (0,target,rayLabel i)) := by
  apply Bracket.fact_sound _ _
  apply h
  fin_cases i <;> simp [rayLabel, drFacts]

theorem support_cut_order (N : Normal S) {ch cg : Fin 4}
    (hh : AllHold (SFact.Holds F.cloud) (drFacts 3 ch))
    (hg : AllHold (SFact.Holds F.cloud) (drFacts 4 cg)) : cg ≤ ch := by
  by_contra! hc
  have v : ch.val < cg.val := hc
  let i : Fin 3 := ⟨ch.val,by omega⟩
  have a := rayLabel_fact F hh i
  have b := rayLabel_fact F hg i
  have na : ¬ i.val < ch.val := by change ¬ ch.val < ch.val; omega
  have nb : i.val < cg.val := v
  simp only [decide_eq_false na, decide_eq_true nb] at a b
  change sarea F.D F.H (F.cloud (rayLabel i)) < 0 at a
  change 0 < sarea F.D F.G (F.cloud (rayLabel i)) at b
  exact (a.not_gt (d_ray_transfer N (F.cloud_square (rayLabel i)).2.2.2 b))

theorem support_lower_R (H : CellPlacement N .lower) : sarea F.D F.G F.R < 0 := by
  rw [sarea_swap₁₂]
  apply neg_neg_of_pos
  apply line_positive H.physical.1
  · rw [← sarea_cycle F.G F.D F.B]
    exact db_right F 1
  · rw [← sarea_cycle F.G F.D F.H]
    exact (d_h_g N).le
  · rw [sarea_self₁₃]

theorem support_upper_R (H : CellPlacement N .upper) : 0 < sarea F.D F.H F.R := by
  have tri : InTriangle F.R F.G F.C F.H :=
    ⟨H.physical.1.2.1,H.physical.1.2.2,H.physical.1.1⟩
  apply line_positive tri (d_h_g N)
  · rw [sarea_cycle F.C F.D F.H, F.top_area]
    exact (sub_pos.mpr (F.dc_actual 7)).le
  · rw [sarea_self₂₃]

def supportRoot (cell : Cell) (ec : ECCut) (h g : Fin 4) (rh rg : Bool) : List SFact :=
  ecFacts ec ++ drFacts 3 h ++ drFacts 4 g ++
    [Bracket.fact (0,3,9) rh,Bracket.fact (0,4,9) rg] ++ supportInitial cell ec

structure RootKey (cell : Cell) where
  eccut : ECCut
  dh : Fin 4
  dg : Fin 4
  rh : Bool
  rg : Bool
  ezero : eccut = .zero → cell = .middle
  ordered : dg ≤ dh
  signsOrdered : rg = true → rh = true
  lower : cell = .lower → rg = false
  upper : cell = .upper → rh = true

def RootKey.facts {cell : Cell} (k : RootKey cell) : List SFact :=
  supportRoot cell k.eccut k.dh k.dg k.rh k.rg

theorem support_roots_complete (H : CellPlacement N cell) :
    ∃ key : RootKey cell, key.eccut.holds F ∧ AllHold (SFact.Holds F.cloud) key.facts := by
  have ce : ∃ e : ECCut, e.holds F := by
    rcases ce_prefix F with h | h | h | h
    · exact ⟨.zero,h⟩
    · exact ⟨.one,h⟩
    · exact ⟨.two,h⟩
    · exact ⟨.three,h⟩
  obtain ⟨ec,he⟩ := ce
  obtain ⟨ch,hh⟩ := drFacts_exhaustive F (Or.inl rfl)
  obtain ⟨cg,hg⟩ := drFacts_exhaustive F (Or.inr rfl)
  have rh : ∃ b : Bool, OrientHolds b (sarea F.D F.H F.R) := by
    have nz := F.cloud_nonzero 0 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change sarea F.D F.H F.R ≠ 0 at nz
    rcases nz.lt_or_gt with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have rg : ∃ b : Bool, OrientHolds b (sarea F.D F.G F.R) := by
    have nz := F.cloud_nonzero 0 4 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change sarea F.D F.G F.R ≠ 0 at nz
    rcases nz.lt_or_gt with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨rh,oh⟩ := rh
  obtain ⟨rg,og⟩ := rg
  have so : rg = true → rh = true := by
    rintro rfl
    cases rh
    · exact (oh.not_gt (d_ray_transfer N (F.right_mem 2).2.2.2 og)).elim
    · rfl
  have lo : cell = .lower → rg = false := by
    rintro rfl
    cases rg
    · rfl
    · exact (og.not_gt (support_lower_R H)).elim
  have hi : cell = .upper → rh = true := by
    rintro rfl
    cases rh
    · exact (oh.not_gt (support_upper_R H)).elim
    · rfl
  let key : RootKey cell := ⟨ec,ch,cg,rh,rg,(support_cut_bounds H ec he).key,
    support_cut_order N hh hg,so,lo,hi⟩
  have rt : AllHold (SFact.Holds F.cloud) [Bracket.fact (0,3,9) rh,Bracket.fact (0,4,9) rg] := by
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · exact Bracket.fact_intro _ _ oh
    · exact Bracket.fact_intro _ _ og
  exact ⟨key,he,((((ecFacts_sound F he).append hh).append hg).append rt).append (supportInitial_sound H he)⟩

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
