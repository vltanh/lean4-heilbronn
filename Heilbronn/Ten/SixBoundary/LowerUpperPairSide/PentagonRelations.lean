module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaGeometry
public import Heilbronn.Ten.Hulls.OccupiedPentagonSupport
public import Heilbronn.Ten.Hulls.PentagonEarBounds
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.PositiveRelations

/-! Pentagon support and occupancy deductions from the stage's known signs. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

open Cover SignTrace
open OneCorner.LowerCentralSidePair (Domain polygon5OK PentagonLabels)
open OneCorner.Pentagon (labelsOK labelsOK_sound hasSign hasSign_sound atLabels)
open Nine.RadialCatalogue (InPolygon)

def inPentagonOK (tb : List SFact) (l : PentagonLabels) (p : ℕ) : Bool :=
  let (a,b,c,d,e) := l
  [(a,b,p),(b,c,p),(c,d,p),(d,e,p),(e,a,p)].all (fun t => hasSign tb t true)

theorem pentagon_convex_of_signs {W : ℕ → Point} {tb : List SFact} (hs : AllHold (SFact.Holds W) tb)
    {a b c d e : ℕ} (hpoly : polygon5OK tb (a,b,c,d,e) true = true) :
    IsConvexPolygon ![W a,W b,W c,W d,W e] := by
  simp only [polygon5OK,List.all_eq_true] at hpoly
  have pabc := hasSign_sound hs (hpoly (a,b,c) (by simp))
  have pabd := hasSign_sound hs (hpoly (a,b,d) (by simp))
  have pabe := hasSign_sound hs (hpoly (a,b,e) (by simp))
  have pacd := hasSign_sound hs (hpoly (a,c,d) (by simp))
  have pace := hasSign_sound hs (hpoly (a,c,e) (by simp))
  have pade := hasSign_sound hs (hpoly (a,d,e) (by simp))
  have pbcd := hasSign_sound hs (hpoly (b,c,d) (by simp))
  have pbce := hasSign_sound hs (hpoly (b,c,e) (by simp))
  have pbde := hasSign_sound hs (hpoly (b,d,e) (by simp))
  have pcde := hasSign_sound hs (hpoly (c,d,e) (by simp))
  intro i j k hij hjk
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk,Fin.reduceLT,Fin.isValue] at hij ⊢ <;>
    fin_cases k <;> simp only [Fin.reduceFinMk,Fin.reduceLT,Fin.isValue] at hjk ⊢
  exacts [pabc,pabd,pabe,pacd,pace,pade,pbcd,pbce,pbde,pcde]

theorem pentagon_occupancy_of_signs {W : ℕ → Point} (D : Domain W) {tb : List SFact}
    (hs : AllHold (SFact.Holds W) tb) (a b c d e p q : ℕ)
    (hl : labelsOK [a,b,c,d,e,p,q] = true) (hpoly : polygon5OK tb (a,b,c,d,e) true = true)
    (hp : inPentagonOK tb (a,b,c,d,e) p = true) (hq : inPentagonOK tb (a,b,c,d,e) q = true) :
    9*(93/1000) ≤ sarea (W a) (W b) (W c)+sarea (W a) (W c) (W d)+sarea (W a) (W d) (W e) ∧
    (1137/100)*(93/1000)*(sarea (W a) (W b) (W e)-sarea (W a) (W b) (W d)) ≤
      sarea (W a) (W b) (W e)*sarea (W a) (W d) (W e) := by
  let V : Fin 5 → Point := ![W a,W b,W c,W d,W e]
  have hV : IsConvexPolygon V := pentagon_convex_of_signs hs hpoly
  have in_poly (x : ℕ) (hh : inPentagonOK tb (a,b,c,d,e) x = true) : InPolygon V (W x) := by
    simp only [inPentagonOK,List.all_eq_true] at hh
    intro i
    rw [finRotate_apply]
    fin_cases i
    exacts [hasSign_sound hs (hh (a,b,x) (by simp)),hasSign_sound hs (hh (b,c,x) (by simp)),
      hasSign_sound hs (hh (c,d,x) (by simp)),hasSign_sound hs (hh (d,e,x) (by simp)),
      hasSign_sound hs (hh (e,a,x) (by simp))]
  obtain ⟨hLt,hnd⟩ := labelsOK_sound hl
  have hm := D.selection [a,b,c,d,e,p,q] (by simp) hLt hnd
  have hvector : atLabels W [a,b,c,d,e,p,q] = ![W a,W b,W c,W d,W e,W p,W q] := by
    funext i
    fin_cases i <;> rfl
  have happend : Fin.append V ![W p,W q] = ![W a,W b,W c,W d,W e,W p,W q] := by
    funext i
    fin_cases i <;> rfl
  rw [hvector] at hm
  have hm' : (93/1000 : ℝ)/2 ≤ minTriangleArea ![W a,W b,W c,W d,W e,W p,W q] := by
    norm_num
    exact hm
  have hP := in_poly p hp
  have hQ := in_poly q hq
  exact ⟨PentagonOccupancy.two_occupants (by norm_num) hV hP hQ (by rwa [happend]),
    PentagonSupport.occupied_product_bound (by norm_num) hV hP hQ hm'⟩

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
