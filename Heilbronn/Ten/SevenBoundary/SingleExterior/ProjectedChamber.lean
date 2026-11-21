module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.EarBounds
public import Heilbronn.Ten.EightBoundary.SignChamber
public import Heilbronn.Ten.Construction.Areas

/-! The sharp twelve-inequality argument after projecting the missing top contact. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ProjectedChamber

open EightBoundary (Chamber eightConfig)
open SameUpperCap (capHull)

structure Signs (a h b c d e f : ℝ) (G O P : Point) : Prop where
  ado : 0 < sarea (0,a) (1,d) O
  bgo : sarea (b,0) G O < 0
  cfp : 0 < sarea (c,0) (f,1) P
  ehp : 0 < sarea (1,e) (0,h) P
  aop : 0 < sarea (0,a) O P
  bop : sarea (b,0) O P < 0
  eop : sarea (1,e) O P < 0
  fop : 0 < sarea (f,1) O P

/-- The top projection increases FGH and preserves the other lower bounds. -/
theorem excluded_of_abscissa {a h b c d e f : ℝ} {G O P : Point}
    (S : Setting a h b c d e f G O P) (H : Signs a h b c d e f G O P)
    (hu : O.1 < P.1) (hv : O.2 < P.2) (hx : b ≤ O.1) : False := by
  let T : Chamber := ⟨a,b,1-e,1-f,1-c,d,G.1,1-h,O.1,O.2,P.1-O.1,P.2-O.2⟩
  let Q := sevenConfig a h b c d e f G O P
  let s := 2*Astar
  obtain ⟨⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,hbf,hfc⟩,_,_⟩ := S.anchors
  obtain ⟨_,hg,_,_,_⟩ := upper_support_height S
  have hf := hb.trans_le hbf
  have hf₁ := hfc.trans_lt hc
  have hT : T.points = eightConfig a b c d e f G.1 h O P := by
    funext i
    fin_cases i <;> simp [T,Chamber.points,eightConfig]
  have hSq : ∀ i, T.points i ∈ unitSquare := by
    rw [hT]
    intro i
    fin_cases i
    · exact ⟨le_rfl,zero_le_one,ha.le,(hah.trans hh).le⟩
    · exact ⟨hb.le,(hbc.trans hc).le,le_rfl,zero_le_one⟩
    · exact ⟨(hb.trans hbc).le,hc.le,le_rfl,zero_le_one⟩
    · exact ⟨zero_le_one,le_rfl,hd.le,(hde.trans he).le⟩
    · exact ⟨zero_le_one,le_rfl,(hd.trans hde).le,he.le⟩
    · exact ⟨hf.le,hf₁.le,zero_le_one,le_rfl⟩
    · exact ⟨S.G_open.1.le,S.G_open.2.1.le,zero_le_one,le_rfl⟩
    · exact ⟨le_rfl,zero_le_one,(ha.trans hah).le,hh.le⟩
    · exact S.O_open.mem
    · exact S.P_open.mem
  have hOrd : T.Ordered := by
    refine ⟨hSq,?_,?_,?_,?_,S.O_open.1,S.O_open.2.2.1,?_,?_,sub_nonneg.mpr hu.le,sub_nonneg.mpr hv.le⟩
    · dsimp [T]; linarith only [hah]
    · dsimp [T]; linarith only [hbc]
    · dsimp [T]; linarith only [hde]
    · dsimp [T]; linarith only [hg]
    · dsimp [T]; linarith only [S.P_open.2.1]
    · dsimp [T]; linarith only [S.P_open.2.2.2]
  have pos (i j k : Fin 10) (hsg : 0 < sarea (Q i) (Q j) (Q k))
      (hij : i ≠ j := by decide) (hjk : j ≠ k := by decide) (hik : i ≠ k := by decide) :
      s ≤ sarea (Q i) (Q j) (Q k) :=
    sarea_ge_of_le_min_of_pos Astar_pos S.clearance i j k hsg hij hjk hik
  have neg (i j k : Fin 10) (hsg : sarea (Q i) (Q j) (Q k) < 0)
      (hij : i ≠ j := by decide) (hjk : j ≠ k := by decide) (hik : i ≠ k := by decide) :
      s ≤ -sarea (Q i) (Q j) (Q k) := by
    have h := two_le_abs (area_of_le_min S.clearance i j k hij hjk hik)
    change s ≤ |sarea (Q i) (Q j) (Q k)| at h
    rwa [abs_of_neg hsg] at h
  have hAG := pos 0 7 1 (S.hull_convex 0 6 7 (by decide) (by decide))
  have hBCD := pos 2 3 4 (S.hull_convex 1 2 3 (by decide) (by decide))
  have hCDE := pos 3 4 5 (S.hull_convex 2 3 4 (by decide) (by decide))
  have hFG := pos 6 7 1 (S.hull_convex 5 6 7 (by decide) (by decide))
  change s ≤ sarea (0,a) G (0,h) at hAG
  change s ≤ sarea (f,1) G (0,h) at hFG
  have hBGO := neg 2 7 8 H.bgo
  change s ≤ -sarea (b,0) G O at hBGO
  have hFG' : s < sarea (f,1) (G.1,1) (0,h) := by
    unfold sarea at hFG ⊢
    nlinarith only [hFG,mul_pos hf (sub_pos.mpr S.G_open.2.2.2)]
  have hBG' : s ≤ -sarea (b,0) (G.1,1) O := by
    unfold sarea at hBGO ⊢
    nlinarith only [hBGO,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr S.G_open.2.2.2.le)]
  have hAG' : s ≤ sarea (0,a) (G.1,1) (0,h) := by simpa [sarea] using hAG
  have hClears : T.Clearances s := by
    constructor <;> rw [hT]
    · exact hAG'
    · exact hBCD
    · exact hCDE
    · exact hFG'.le
    · exact pos 0 4 8 H.ado
    · exact hBG'
    · exact pos 3 6 9 H.cfp
    · exact pos 5 1 9 H.ehp
    · exact pos 0 8 9 H.aop
    · exact neg 2 8 9 H.bop
    · exact neg 5 8 9 H.eop
    · exact pos 6 8 9 H.fop
  have hc := (T.bound_of_clearances hOrd (sub_pos.mpr hu) (sub_pos.mpr hv)
    (mul_pos (by norm_num) Astar_pos) hClears).2 rfl
  have heq : sarea (T.points 5) (T.points 6) (T.points 7) = s := by
    rw [hc]
    exact Construction.sarea_activeTriangles 11
  rw [hT] at heq
  exact hFG'.ne heq.symm

end Heilbronn.Ten.SevenBoundary.SingleExterior.ProjectedChamber
