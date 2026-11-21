module

public import Heilbronn.Ten.SevenBoundary.HeptagonOneEar.Factors
public import Heilbronn.Ten.SevenBoundary.BoundaryBounds
public import Heilbronn.Nine.EightBoundary.Basic
public import Heilbronn.Nine.SixBoundary.Setting
public import Heilbronn.Ten.Hulls.QuadrilateralOccupancy

/-! The real configurations and starting orientations of the one-ear count. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.HeptagonOneEar

open Nine.SevenBoundary (InHeptagon)
open Nine.SixBoundary (InLowerQuad InUpperQuad)
open Cover SignTrace Cert.Expr

/-- The lower, upper and ear points are the three interior points of the contact heptagon. -/
structure Setting (a h b c d e f : ℝ) (G O P : Point) : Prop where
  anchors : SevenAnchors a h b c d e f
  height : e ≤ h
  minimum : 93 / 2000 ≤ minTriangleArea (sevenConfig a h b c d e f G O P)
  G_open : InOpenSquare G
  O_open : InOpenSquare O
  P_open : InOpenSquare P
  G_in : InHeptagon a h b c d e f G
  O_in : InHeptagon a h b c d e f O
  P_in : InHeptagon a h b c d e f P
  lower : InLowerQuad a h b c G
  upper : InUpperQuad h c e f O
  ear : InTriangle P (c,0) (1,d) (1,e)

def indexOrder : Fin 10 → Fin 10 := ![0,2,3,4,5,6,1,7,8,9]

theorem indexOrder_injective : Function.Injective indexOrder := by decide

/-- The positions arranged in manuscript order (A,B,C,D,E,F,H,G,O,P). -/
def vertices (a h b c d e f : ℝ) (G O P : Point) (i : ℕ) : Point :=
  if hi : i < 10 then sevenConfig a h b c d e f G O P (indexOrder ⟨i,hi⟩) else (0,0)

/-- The box coordinates, padded with zeros. -/
def physical (a h b c d e f : ℝ) (G O P : Point) : ℕ → ℝ :=
  fun i => if hi : i < 13 then (![a,b,c,d,e,f,G.1,h,G.2,O.1,O.2,P.1,P.2] : Fin 13 → ℝ) ⟨i,hi⟩ else 0

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => vertices a h b c d e f G O P
local notation "z" => physical a h b c d e f G O P
local notation "s" => (93 / 1000 : ℝ)

/-- The expression points evaluate to the original contact and interior points. -/
theorem eval_point (i : ℕ) : ((point i).1.eval (unitCoordinates z), (point i).2.eval (unitCoordinates z)) = V i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals simp [point, physical, vertices, indexOrder, sevenConfig]

theorem eval_tri (t : Bracket) : (tri t).eval (unitCoordinates z) = t.eval V := by
  rw [tri, eval_esarea, eval_point, eval_point, eval_point]
  rfl

/-- Every distinct triple of manuscript labels has the working clearance. -/
theorem Setting.abs_area (S : Setting a h b c d e f G O P) {i j k : ℕ}
    (hi : i < 10) (hj : j < 10) (hk : k < 10) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    s ≤ |sarea (V i) (V j) (V k)| := by
  let u : Fin 10 := ⟨i,hi⟩
  let v : Fin 10 := ⟨j,hj⟩
  let w : Fin 10 := ⟨k,hk⟩
  simp only [vertices, dite_eq_left hi, dite_eq_left hj, dite_eq_left hk]
  have hh := two_le_abs (area_of_le_min S.minimum (indexOrder u) (indexOrder v) (indexOrder w)
    (indexOrder_injective.ne (fun h => hij (congrArg Fin.val h)))
    (indexOrder_injective.ne (fun h => hjk (congrArg Fin.val h)))
    (indexOrder_injective.ne (fun h => hik (congrArg Fin.val h))))
  linarith only [hh]

theorem Setting.signed_area (S : Setting a h b c d e f G O P) {t : Bracket} {sg : Bool}
    (hi : t.1 < 10) (hj : t.2.1 < 10) (hk : t.2.2 < 10) (hs : OrientHolds sg (t.eval V)) :
    s ≤ sgArea sg (t.eval V) := by
  obtain ⟨hij,hjk,hik⟩ := orient_idx_ne hs
  rw [sgArea_eq_abs hs]
  exact S.abs_area hi hj hk hij hjk hik

theorem Setting.orient_ne (S : Setting a h b c d e f G O P) {i j k : ℕ}
    (hi : i < 10) (hj : j < 10) (hk : k < 10) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    sarea (V i) (V j) (V k) ≠ 0 := by
  intro he
  have ha := S.abs_area hi hj hk hij hjk hik
  rw [he, abs_zero] at ha
  norm_num at ha

/-- The anchors inherit their strict convexity from the boundary octagon with an extra top point. -/
theorem anchors_convex (hA : SevenAnchors a h b c d e f) : IsConvexPolygon (fun i : Fin 7 => V i.val) := by
  obtain ⟨⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,hbf,hfc⟩,_,_⟩ := hA
  have hf := hb.trans_le hbf
  have ho := Nine.EightBoundary.octagon_convex (a := a) (b := b) (c := c) (d := d) (e := e) (f := f)
    (g := f/2) (h := h) ⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,by linarith,by linarith,hfc.trans_lt hc⟩
  let q := Fin.succAbove (6 : Fin 8)
  have hq : StrictMono q := Fin.strictMono_succAbove _
  have eq (i : Fin 7) : Nine.EightBoundary.octagon a b c d e f (f/2) h (q i) = V i.val := by
    have hq' : ∀ i : Fin 7, q i = (![0,1,2,3,4,5,7] : Fin 7 → Fin 8) i := by decide +kernel
    rw [hq']
    fin_cases i <;> simp [Nine.EightBoundary.octagon, vertices, indexOrder, sevenConfig]
  intro i j k hij hjk
  simpa only [eq] using ho (q i) (q j) (q k) (hq hij) (hq hjk)

theorem Setting.ears (S : Setting a h b c d e f G O P) :
    s ≤ a*(c-b) ∧ s ≤ b*(h-a) ∧ s ≤ d*(c-b) ∧ s ≤ (1-c)*(e-d) ∧
      s ≤ 1-h+f*(h-e) := by
  have hc := anchors_convex (G := G) (O := O) (P := P) S.anchors
  have ear {i j k : Fin 7} (hij : i < j) (hjk : j < k) : s ≤ sarea (V i) (V j) (V k) := by
    have ht := S.abs_area (show i.val < 10 by omega) (show j.val < 10 by omega) (show k.val < 10 by omega)
      (fun he => hij.ne (Fin.ext he)) (fun he => hjk.ne (Fin.ext he)) (fun he => (hij.trans hjk).ne (Fin.ext he))
    rwa [abs_of_pos (hc i j k hij hjk)] at ht
  have hABC := ear (i := 0) (j := 1) (k := 2) (by decide) (by decide)
  have hABH := ear (i := 0) (j := 1) (k := 6) (by decide) (by decide)
  have hBCD := ear (i := 1) (j := 2) (k := 3) (by decide) (by decide)
  have hCDE := ear (i := 2) (j := 3) (k := 4) (by decide) (by decide)
  have hEFH := ear (i := 4) (j := 5) (k := 6) (by decide) (by decide)
  simp [vertices,indexOrder,sevenConfig,sarea] at hABC hABH hBCD hCDE hEFH
  exact ⟨by linarith only [hABC],by linarith only [hABH],by linarith only [hBCD],
    by linarith only [hCDE],by linarith only [hEFH]⟩

end
end Heilbronn.Ten.SevenBoundary.HeptagonOneEar
