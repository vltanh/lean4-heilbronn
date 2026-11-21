module

public import Heilbronn.Ten.SixBoundary.OppositeCaps
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Tables

/-! The opposite-side count cases reduce to the unresolved arithmetic routes. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps

open Cover
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open TwoLowerSide (physical vertices)

def UpperCrossing.residualRoutes : UpperCrossing → List Route
  | .AB_RE => UpperSigns.AB_RE.Catalogue.tree.residual UpperSigns.AB_RE.Catalogue.closedLeaves
  | .AB_EF => UpperSigns.AB_EF.Catalogue.tree.residual UpperSigns.AB_EF.Catalogue.closedLeaves
  | .AB_FS => UpperSigns.AB_FS.Catalogue.tree.residual UpperSigns.AB_FS.Catalogue.closedLeaves
  | .BC_EF => UpperSigns.BC_EF.Catalogue.tree.residual UpperSigns.BC_EF.Catalogue.closedLeaves
  | .BC_FS => UpperSigns.BC_FS.Catalogue.tree.residual UpperSigns.BC_FS.Catalogue.closedLeaves
  | .CR_FS => UpperSigns.CR_FS.Catalogue.tree.residual UpperSigns.CR_FS.Catalogue.closedLeaves
  | .CR_SH => UpperSigns.CR_SH.Catalogue.tree.residual UpperSigns.CR_SH.Catalogue.closedLeaves
  | .RE_SH => UpperSigns.RE_SH.Catalogue.tree.residual UpperSigns.RE_SH.Catalogue.closedLeaves
  | .RE_HA => UpperSigns.RE_HA.Catalogue.tree.residual UpperSigns.RE_HA.Catalogue.closedLeaves
  | .EF_HA => UpperSigns.EF_HA.Catalogue.tree.residual UpperSigns.EF_HA.Catalogue.closedLeaves

/-- The AB/EF mixed crossing has three closed coordinate regions. -/
inductive MixedChart
  | crossing (c : MixedCrossing)
  | abefLowX
  | abefLowY

def MixedChart.crossingPair : MixedChart → MixedCrossing
  | .crossing c => c
  | .abefLowX | .abefLowY => .AB_EF

def MixedChart.coordinateOrder (a b : ℝ) (P : Point) : MixedChart → Prop
  | .crossing .AB_EF => b ≤ P.1 ∧ a ≤ P.2
  | .abefLowX => P.1 ≤ b
  | .abefLowY => b ≤ P.1 ∧ P.2 ≤ a
  | _ => True

def MixedChart.residualRoutes : MixedChart → List Route
  | .crossing .AB_RE => MixedSigns.AB_RE.Catalogue.tree.residual MixedSigns.AB_RE.Catalogue.closedLeaves
  | .crossing .AB_EF => MixedSigns.AB_EF.Cataloguegood.tree.residual MixedSigns.AB_EF.Cataloguegood.closedLeaves
  | .crossing .AB_FS => MixedSigns.AB_FS.Catalogue.tree.residual MixedSigns.AB_FS.Catalogue.closedLeaves
  | .crossing .BC_EF => MixedSigns.BC_EF.Catalogue.tree.residual MixedSigns.BC_EF.Catalogue.closedLeaves
  | .crossing .BC_FS => MixedSigns.BC_FS.Catalogue.tree.residual MixedSigns.BC_FS.Catalogue.closedLeaves
  | .crossing .BC_SH => MixedSigns.BC_SH.Catalogue.tree.residual MixedSigns.BC_SH.Catalogue.closedLeaves
  | .crossing .HA_CR => MixedSigns.CR_HA.Catalogue.tree.residual MixedSigns.CR_HA.Catalogue.closedLeaves
  | .crossing .HA_RE => MixedSigns.RE_HA.Catalogue.tree.residual MixedSigns.RE_HA.Catalogue.closedLeaves
  | .crossing .HA_EF => MixedSigns.EF_HA.Catalogue.tree.residual MixedSigns.EF_HA.Catalogue.closedLeaves
  | .abefLowX => MixedSigns.AB_EF.Cataloguelowx.tree.residual MixedSigns.AB_EF.Cataloguelowx.closedLeaves
  | .abefLowY => MixedSigns.AB_EF.Cataloguelowy.tree.residual MixedSigns.AB_EF.Cataloguelowy.closedLeaves

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem UpperCrossing.reaches_residual (r : UpperCrossing) (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) r.pair.1 r.pair.2) :
    ∃ v ∈ r.residualRoutes, v.path.Holds W z := by
  cases r
  · exact UpperSigns.AB_RE.Catalogue.reaches_residual p hc
  · exact UpperSigns.AB_EF.Catalogue.reaches_residual p hc
  · exact UpperSigns.AB_FS.Catalogue.reaches_residual p hc
  · exact UpperSigns.BC_EF.Catalogue.reaches_residual p hc
  · exact UpperSigns.BC_FS.Catalogue.reaches_residual p hc
  · exact UpperSigns.CR_FS.Catalogue.reaches_residual p hc
  · exact UpperSigns.CR_SH.Catalogue.reaches_residual p hc
  · exact UpperSigns.RE_SH.Catalogue.reaches_residual p hc
  · exact UpperSigns.RE_HA.Catalogue.reaches_residual p hc
  · exact UpperSigns.EF_HA.Catalogue.reaches_residual p

/-- The open square and a competitive minimum force a route in one of the
tabulated two-upper opposite-side placements. -/
theorem UpperPlacement.exists_residual (p : UpperPlacement a h b c e f X) :
    ∃ r : UpperCrossing, Crossings V (X 0) (X 1) r.pair.1 r.pair.2 ∧
      AllHold (SFact.Holds W) r.base ∧ ∃ v ∈ r.residualRoutes, v.path.Holds W z := by
  obtain ⟨r,hc,hs⟩ := p.exists_crossing
  exact ⟨r,hc,hs,r.reaches_residual p hc⟩

theorem MixedCrossing.reaches_residual (r : MixedCrossing) (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) r.pair.1 r.pair.2) :
    ∃ m : MixedChart, m.crossingPair = r ∧ m.coordinateOrder a b (X 0) ∧
      ∃ v ∈ m.residualRoutes, v.path.Holds W z := by
  cases r
  · exact ⟨.crossing .AB_RE,rfl,trivial,MixedSigns.AB_RE.Catalogue.reaches_residual p hc⟩
  · rcases le_total b (X 0).1 with hx | hx
    · rcases le_total a (X 0).2 with hy | hy
      · exact ⟨.crossing .AB_EF,rfl,⟨hx,hy⟩,MixedSigns.AB_EF.Cataloguegood.reaches_residual p hc hx hy⟩
      · exact ⟨.abefLowY,rfl,⟨hx,hy⟩,MixedSigns.AB_EF.Cataloguelowy.reaches_residual p hc⟩
    · exact ⟨.abefLowX,rfl,hx,MixedSigns.AB_EF.Cataloguelowx.reaches_residual p hc⟩
  · exact ⟨.crossing .AB_FS,rfl,trivial,MixedSigns.AB_FS.Catalogue.reaches_residual p hc⟩
  · exact ⟨.crossing .BC_EF,rfl,trivial,MixedSigns.BC_EF.Catalogue.reaches_residual p hc⟩
  · exact ⟨.crossing .BC_FS,rfl,trivial,MixedSigns.BC_FS.Catalogue.reaches_residual p hc⟩
  · exact ⟨.crossing .BC_SH,rfl,trivial,MixedSigns.BC_SH.Catalogue.reaches_residual p hc⟩
  · exact ⟨.crossing .HA_CR,rfl,trivial,MixedSigns.CR_HA.Catalogue.reaches_residual p hc⟩
  · exact ⟨.crossing .HA_RE,rfl,trivial,MixedSigns.RE_HA.Catalogue.reaches_residual p⟩
  · exact ⟨.crossing .HA_EF,rfl,trivial,MixedSigns.EF_HA.Catalogue.reaches_residual p⟩

/-- The mixed case reaches one of the nine crossings and its remaining routes. -/
theorem MixedPlacement.exists_residual (p : MixedPlacement a h b c e f X) :
    ∃ m : MixedChart,
      Crossings V (X 0) (X 1) m.crossingPair.pair.1 m.crossingPair.pair.2 ∧
      AllHold (SFact.Holds W) m.crossingPair.base ∧ m.coordinateOrder a b (X 0) ∧
      ∃ v ∈ m.residualRoutes, v.path.Holds W z := by
  obtain ⟨r,hc,hs⟩ := p.exists_crossing
  obtain ⟨m,hm,ho,hr⟩ := r.reaches_residual p hc
  exact ⟨m,hm.symm ▸ hc,hm.symm ▸ hs,ho,hr⟩

/-- Keep exactly those upper crossings with at least one residual route. -/
def UpperCrossing.pending : List UpperCrossing :=
  [.AB_RE,.AB_EF,.AB_FS,.BC_EF,.BC_FS,.CR_FS,.CR_SH,.RE_SH,.RE_HA,.EF_HA].filter
    fun r => !r.residualRoutes.isEmpty

/-- Keep exactly those mixed crossings or coordinate regions with a residual route. -/
def MixedChart.pending : List MixedChart :=
  [.crossing .AB_RE,.crossing .AB_EF,.crossing .AB_FS,.crossing .BC_EF,.crossing .BC_FS,
    .crossing .BC_SH,.crossing .HA_CR,.crossing .HA_RE,.crossing .HA_EF,.abefLowX,.abefLowY].filter
    fun m => !m.residualRoutes.isEmpty

/-- A two-upper placement reaches one of the crossings still represented in the
residual catalogue. -/
theorem UpperPlacement.exists_pending (p : UpperPlacement a h b c e f X) :
    ∃ r ∈ UpperCrossing.pending,
      Crossings V (X 0) (X 1) r.pair.1 r.pair.2 ∧
      AllHold (SFact.Holds W) r.base ∧ ∃ v ∈ r.residualRoutes, v.path.Holds W z := by
  obtain ⟨r,hc,hs,v,hv,hpath⟩ := p.exists_residual
  refine ⟨r,List.mem_filter.mpr ⟨?_,?_⟩,hc,hs,v,hv,hpath⟩
  · cases r <;> simp
  · cases h : r.residualRoutes with
    | nil => simp [h] at hv
    | cons => simp

/-- A mixed placement reaches a crossing or coordinate region still represented
in the residual catalogue. -/
theorem MixedPlacement.exists_pending (p : MixedPlacement a h b c e f X) :
    ∃ m ∈ MixedChart.pending,
      Crossings V (X 0) (X 1) m.crossingPair.pair.1 m.crossingPair.pair.2 ∧
      AllHold (SFact.Holds W) m.crossingPair.base ∧ m.coordinateOrder a b (X 0) ∧
      ∃ v ∈ m.residualRoutes, v.path.Holds W z := by
  obtain ⟨m,hc,hs,ho,v,hv,hpath⟩ := p.exists_residual
  refine ⟨m,List.mem_filter.mpr ⟨?_,?_⟩,hc,hs,ho,v,hv,hpath⟩
  · cases m with
    | crossing c => cases c <;> simp
    | abefLowX => simp
    | abefLowY => simp
  · cases h : m.residualRoutes with
    | nil => simp [h] at hv
    | cons => simp

private theorem labels_distinct (ha : NAnchors a h b c e f) (hs : ∀ i, InOpenSquare (X i))
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X)) {i j : Fin 4} {u v : Cell}
    (huv : u ≠ v) (hu : InCell a h b c e f (X i) u)
    (hv : InCell a h b c e f (X j) v) : i ≠ j := by
  rintro rfl
  obtain ⟨_,_,huniq⟩ := free_placement ha hm i (hs i)
  exact huv ((huniq u hu).trans (huniq v hv).symm)

private theorem placement_of_relabeling (ha : NAnchors a h b c e f)
    (hs : ∀ i, InOpenSquare (X i))
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (σ : Fin 4 → Fin 4) (hσ : Function.Injective σ)
    (hR : InCell a h b c e f (X (σ 2)) .right)
    (hS : InCell a h b c e f (X (σ 3)) .left) :
    Placement a h b c e f (X ∘ σ) := by
  refine ⟨ha,fun i => (hs (σ i)).mem,relabel_clearance hm σ hσ,?_,?_⟩
  · change sarea (c,0) (1,e) (X (σ 2)) < 0
    rw [sarea_swap₁₂]
    exact neg_lt_zero.mpr hR.1
  · change sarea (f,1) (0,h) (X (σ 3)) < 0
    rw [sarea_swap₁₂]
    exact neg_lt_zero.mpr hS.1

/-- Relabel the free points of the two-upper opposite-side count. -/
theorem exists_upper_of_counts (ha : NAnchors a h b c e f) (hs : ∀ i, InOpenSquare (X i))
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hU : 2 ≤ cellCount a h b c e f X .upper)
    (hR : 0 < cellCount a h b c e f X .right) (hS : 0 < cellCount a h b c e f X .left) :
    ∃ (a' h' b' c' e' f' : ℝ) (Y : Fin 4 → Point), UpperPlacement a' h' b' c' e' f' Y := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hU
  obtain ⟨r,hr⟩ := Finset.card_pos.mp hR
  obtain ⟨s,hs'⟩ := Finset.card_pos.mp hS
  have hi := mem_cellIndices.mp hi
  have hj := mem_cellIndices.mp hj
  have hr := mem_cellIndices.mp hr
  have hs' := mem_cellIndices.mp hs'
  let σ : Fin 4 → Fin 4 := ![i,j,r,s]
  have hσ : Function.Injective σ := by
    rw [← List.nodup_ofFn]
    simp [σ,List.ofFn_succ,hij,labels_distinct ha hs hm (by decide) hi hr,
      labels_distinct ha hs hm (by decide) hi hs',labels_distinct ha hs hm (by decide) hj hr,
      labels_distinct ha hs hm (by decide) hj hs',labels_distinct ha hs hm (by decide) hr hs']
  exact exists_upper_ordered (placement_of_relabeling ha hs hm σ hσ hr hs')
    (fun i => hs (σ i)) hi hj

/-- Relabel the free points of the mixed opposite-side count. -/
theorem exists_mixed_of_counts (ha : NAnchors a h b c e f) (hs : ∀ i, InOpenSquare (X i))
    (hm : Astar ≤ minTriangleArea (sixConfig a h b c e f X))
    (hL : 0 < cellCount a h b c e f X .lower) (hU : 0 < cellCount a h b c e f X .upper)
    (hR : 0 < cellCount a h b c e f X .right) (hS : 0 < cellCount a h b c e f X .left) :
    ∃ (a' h' b' c' e' f' : ℝ) (Y : Fin 4 → Point), MixedPlacement a' h' b' c' e' f' Y := by
  have hm' := threshold_lt_Astar.le.trans hm
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hL
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hU
  obtain ⟨r,hr⟩ := Finset.card_pos.mp hR
  obtain ⟨s,hs'⟩ := Finset.card_pos.mp hS
  have hi := mem_cellIndices.mp hi
  have hj := mem_cellIndices.mp hj
  have hr := mem_cellIndices.mp hr
  have hs' := mem_cellIndices.mp hs'
  let σ : Fin 4 → Fin 4 := ![i,j,r,s]
  have hσ : Function.Injective σ := by
    rw [← List.nodup_ofFn]
    simp [σ,List.ofFn_succ,labels_distinct ha hs hm' (by decide) hi hj,
      labels_distinct ha hs hm' (by decide) hi hr,labels_distinct ha hs hm' (by decide) hi hs',
      labels_distinct ha hs hm' (by decide) hj hr,labels_distinct ha hs hm' (by decide) hj hs',
      labels_distinct ha hs hm' (by decide) hr hs']
  exact exists_mixed_ordered (placement_of_relabeling ha hs hm' σ hσ hr hs')
    (fun i => hs (σ i)) hi hj (relabel_clearance hm σ hσ)

/-- Empty upper crossing coverage excludes the two-upper opposite-side count. -/
theorem upper_count_false_of_empty_pending (hcover : UpperCrossing.pending = [])
    (ha : NAnchors a h b c e f) (hs : ∀ i, InOpenSquare (X i))
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hU : 2 ≤ cellCount a h b c e f X .upper)
    (hR : 0 < cellCount a h b c e f X .right) (hS : 0 < cellCount a h b c e f X .left) : False := by
  obtain ⟨_, _, _, _, _, _, _, p⟩ := exists_upper_of_counts ha hs hm hU hR hS
  obtain ⟨r, hr, _⟩ := p.exists_pending
  simp [hcover] at hr

/-- Empty mixed crossing coverage excludes the mixed opposite-side count. -/
theorem mixed_count_false_of_empty_pending (hcover : MixedChart.pending = [])
    (ha : NAnchors a h b c e f) (hs : ∀ i, InOpenSquare (X i))
    (hm : Astar ≤ minTriangleArea (sixConfig a h b c e f X))
    (hL : 0 < cellCount a h b c e f X .lower) (hU : 0 < cellCount a h b c e f X .upper)
    (hR : 0 < cellCount a h b c e f X .right) (hS : 0 < cellCount a h b c e f X .left) : False := by
  obtain ⟨_, _, _, _, _, _, _, p⟩ := exists_mixed_of_counts ha hs hm hL hU hR hS
  obtain ⟨r, hr, _⟩ := p.exists_pending
  simp [hcover] at hr

end Heilbronn.Ten.SixBoundary.OppositeCaps
