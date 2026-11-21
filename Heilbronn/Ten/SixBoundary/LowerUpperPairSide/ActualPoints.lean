module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ArcCuts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.Clipping
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.Domain

/-! Actual points in the numeric label order used by the BIIR certificates. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

open Nine.RadialCatalogue (InPolygon)
open OneCorner.LowerCentralSidePair (Domain)

def pointAt (a h b c e f : ℝ) (X : Fin 4 → Point) (i : ℕ) : Point :=
  if hi : i < 10 then cloud a h b c e f X ⟨i,hi⟩ else (0,0)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}

theorem pointAt_fin (i : Fin 10) : pointAt a h b c e f X i.val = cloud a h b c e f X i := by
  simp only [pointAt,i.isLt,dite_true,Fin.eta]

theorem Setting.domain (S : Setting a h b c e f X) : Domain (pointAt a h b c e f X) := by
  have hcloud : (fun i : Fin 10 => pointAt a h b c e f X i.val) = cloud a h b c e f X :=
    funext pointAt_fin
  refine ⟨hcloud ▸ S.cloud_clearance,?_⟩
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  intro i
  rw [pointAt_fin]
  fin_cases i
  · exact ⟨le_rfl,zero_le_one,ha.le,(hah.trans hh).le⟩
  · exact ⟨hb.le,(hbc.trans hc).le,le_rfl,zero_le_one⟩
  · exact ⟨(hb.trans hbc).le,hc.le,le_rfl,zero_le_one⟩
  · exact ⟨zero_le_one,le_rfl,(ha.trans_le hae).le,(heh.trans_lt hh).le⟩
  · exact ⟨(hb.trans_le hbf).le,(hfc.trans_lt hc).le,zero_le_one,le_rfl⟩
  · exact ⟨le_rfl,zero_le_one,(ha.trans hah).le,hh.le⟩
  · exact (S.free_open 0).mem
  · exact (S.free_open 1).mem
  · exact (S.free_open 2).mem
  · exact (S.free_open 3).mem

theorem Setting.interior_in_hull (S : Setting a h b c e f X) (i : Fin 3) :
    InPolygon (hull a h b c e f X) (X (i.castLE (by decide))) := by
  fin_cases i
  · exact S.lower_in_hull
  · exact S.upper_in_hull (Or.inl rfl)
  · exact S.upper_in_hull (Or.inr rfl)

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
