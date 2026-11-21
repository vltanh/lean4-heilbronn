module

public import Heilbronn.Ten.SixBoundary.SidePairCases.AreaBounds

/-! The rational coordinate ranges for both side-pair cases. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.SidePairCases

open Normalization
open TwoLowerSide (physical)

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point} {m : Mode}

theorem Setting.q_costs (p : Setting a h b c e f X m) :
    3*(93/1000) ≤ (X 1).1-c ∧ 3*(93/1000) ≤ e-(X 1).2 ∧
      3*(93/1000) ≤ e*((X 1).1-c) ∧ 3*(93/1000) ≤ (1-c)*(e-(X 1).2) :=
  right_costs (by norm_num) p.anchors (p.square 1) p.side_area

theorem Setting.r_costs (p : Setting a h b c e f X m) :
    93/1000 ≤ (X 2).1-c ∧ 93/1000 ≤ e-(X 2).2 ∧
      93/1000 ≤ e*((X 2).1-c) ∧ 93/1000 ≤ (1-c)*(e-(X 2).2) :=
  right_costs (by norm_num) p.anchors (p.square 2)
    (p.area_ge 4 3 8 (by decide) (by decide) (by decide) p.nested.1)

theorem Setting.opposite_box (p : Setting a h b c e f X .opposite) :
    WithinBox .opposite (physical a h b c e f X) := by
  obtain ⟨ha',hb'⟩ := lower_contacts_gt p.anchors p.clearance
  obtain ⟨_,_,he',hf'⟩ := exterior_anchor_bounds p.anchors p.clearance
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := p.anchors
  have hF : 3720/8963 ≤ f := by
    have hsup := p.left_costs.2.2.2.2
    nlinarith only [hsup,mul_le_mul_of_nonneg_left (sub_le_sub_left ha'.le 1) (hb.trans_le hbf).le]
  have hH : h ≤ 814/907 := by
    have hg := p.left_costs.2.2.1
    have hhx := mul_le_mul_of_nonneg_left (sub_le_self f (p.square 3).1) (sub_nonneg.mpr hh.le)
    have hf := mul_le_mul_of_nonneg_left hf' (sub_nonneg.mpr hh.le)
    nlinarith only [hg,hhx,hf]
  have hC : c ≤ 628/907 := by linarith only [p.c_right_max he']
  have hE := p.e_support_floor
  have hQ : 4553559/8963000 ≤ (X 1).1 := by linarith only [p.q_costs.1,hF.trans hfc]
  have hS : 7762059/8963000 ≤ (X 3).2 := by linarith only [p.left_costs.2.1,hE.trans heh]
  have hV := (free_coordinates_ge_closed p.anchors p.clearance 1 (p.square 1)).2
  have hJ := (free_coordinates_ge_closed p.anchors p.clearance 3 (p.square 3)).1
  norm_num at he' hf'
  intro i
  fin_cases i <;> norm_num [physical,Mode.lo,Mode.hi,Mode.lower,Mode.upper]
  exacts [⟨ha'.le,hae.trans he'⟩,⟨hb'.le,hbf.trans hf'⟩,⟨hF.trans hfc,hC⟩,⟨hE,he'⟩,
    ⟨hF,hf'⟩,⟨hE.trans heh,hH⟩,⟨(p.square 0).1,(p.square 0).2.1⟩,
    ⟨(p.square 0).2.2.1,(p.square 0).2.2.2⟩,⟨hQ,(p.square 1).2.1⟩,
    ⟨hV,(p.square 1).2.2.2⟩,⟨(p.square 2).1,(p.square 2).2.1⟩,
    ⟨(p.square 2).2.2.1,(p.square 2).2.2.2⟩,⟨hJ,(p.square 3).2.1⟩,⟨hS,(p.square 3).2.2.2⟩]

theorem Setting.top_box (p : Setting a h b c e f X .top) :
    WithinBox .top (physical a h b c e f X) := by
  obtain ⟨ha',hb'⟩ := lower_contacts_gt p.anchors p.clearance
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := p.anchors
  have he0 := sub_nonneg.mpr (heh.trans hh.le)
  have hf0 := sub_nonneg.mpr (hfc.trans hc.le)
  have hv := p.top_costs.2.2.2.2
  have hE : e ≤ 8033/8963 := by
    nlinarith only [hv,mul_le_mul_of_nonneg_left (sub_le_sub_left (hb'.le.trans hbf) 1) he0]
  have hF : f ≤ 8033/8963 := by
    nlinarith only [hv,mul_le_mul_of_nonneg_right (sub_le_sub_left (ha'.le.trans hae) 1) hf0]
  have hC : c ≤ 5532323/8033000 := by linarith only [p.c_right_max hE]
  have hC' : 135501/250000 ≤ c := by
    simpa using p.lower_floor.trans (mul_le_mul_of_nonneg_right hh.le (hb.trans hbc).le)
  have hE' := p.e_support_floor
  have hQ : 158751/250000 ≤ (X 1).1 := by linarith only [p.q_costs.1,hC']
  have hR : 158751/250000 ≤ (X 2).1 := by
    linarith only [p.r_costs.1,hC',show 135501/250000 ≤ c from hC']
  have hSx : 1967/10000 ≤ (X 3).1 := by linarith only [p.top_costs.1,hb'.le.trans hbf]
  have hSy : 7762059/8963000 ≤ (X 3).2 := by linarith only [p.top_costs.2.1,hE']
  obtain ⟨hP,hP'⟩ := free_coordinates_ge_closed p.anchors p.clearance 0 (p.square 0)
  have hV := (free_coordinates_ge_closed p.anchors p.clearance 1 (p.square 1)).2
  have hW := (free_coordinates_ge_closed p.anchors p.clearance 2 (p.square 2)).2
  intro i
  fin_cases i <;> norm_num [physical,Mode.lo,Mode.hi,Mode.lower,Mode.upper]
  exacts [⟨ha'.le,hae.trans hE⟩,⟨hb'.le,hbf.trans hF⟩,⟨hC',hC⟩,⟨hE',hE⟩,
    ⟨hb'.le.trans hbf,hF⟩,⟨hE'.trans heh,hh.le⟩,⟨hP,(p.square 0).2.1⟩,
    ⟨hP',(p.square 0).2.2.2⟩,⟨hQ,(p.square 1).2.1⟩,⟨hV,(p.square 1).2.2.2⟩,
    ⟨hR,(p.square 2).2.1⟩,⟨hW,(p.square 2).2.2.2⟩,
    ⟨hSx,(p.square 3).2.1⟩,⟨hSy,(p.square 3).2.2.2⟩]

end

end Heilbronn.Ten.SixBoundary.SidePairCases
