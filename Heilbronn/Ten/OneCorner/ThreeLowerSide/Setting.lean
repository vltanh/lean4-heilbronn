module

public import Heilbronn.Ten.OneCorner.ThreeLowerSide.SideSigns
public import Heilbronn.Ten.OneCorner.Pentagon.LineRoots
import Heilbronn.Nine.C1.OneLower.CompB

/-! The four placements of the remaining two labels after normalizing the lower mesh. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.ThreeLowerSide

open Pentagon
open Nine.CornerFamilies (MeshLabelled)
open Nine.SixBoundary (transpose sarea_transpose)

inductive Location
  | central | right | top | left
  deriving DecidableEq

def Location.cell : Location → Cell
  | .central => .central
  | .right => .right
  | .top => .top
  | .left => .left

def Location.transpose : Location → Location
  | .right => .left
  | .left => .right
  | k => k

theorem Location.cell_transpose (k : Location) : k.transpose.cell = k.cell.transpose := by
  cases k <;> rfl

structure Frame (h c d f : ℝ) (X Y Z P Q : Point) (p q : Location) : Prop where
  lower : LowerCore h c d f X Y Z P Q
  locP : InCell h c d f P p.cell
  locQ : InCell h c d f Q q.cell

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "W" => config h c d f ![X,Y,Z,P,Q]
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)

theorem above_hc {R : Point} (ha : C1Anchors h c d f) (hs : R ∈ unitSquare)
    (p : Location) (hp : InCell h c d f R p.cell) : 0 < sarea H C R := by
  cases p
  · exact (show Nine.QuadrilateralHull.InQuad R H C (1,d) (f,1) from hp).1
  · exact (right_edges ha hs hp).hc
  · exact (ThreeLowerTwoTop.top_edges ha hs hp).hc
  · have he := (left_as_right ha hs hp).hc
    simpa only [show ((0,c) : Point) = transpose C from rfl,show ((h,0) : Point) = transpose H from rfl,
      sarea_transpose,sarea_swap₁₂ C H R,neg_neg] using he

theorem frame_of_mesh {p q : Location} (ha : C1Anchors h c d f)
    (hm : 93/2000 ≤ minTriangleArea W) (hmesh : MeshLabelled H O C X Y Z)
    (hp : InCell h c d f P p.cell) (hq : InCell h c d f Q q.cell)
    (hsP : P ∈ unitSquare) (hsQ : Q ∈ unitSquare) (ho : sarea H P Q < 0) :
    Frame h c d f X Y Z P Q p q := by
  have hL := lower_mesh_of_labelled ha hmesh
  have hs₀ := config_mem (X := fun _ => O) ha fun _ => ⟨le_rfl,zero_le_one,le_rfl,zero_le_one⟩
  have lower_sq {T : Point} (hi : InTriangle T O C H) : T ∈ unitSquare :=
    Nine.C1OneLowerB.inSquare_of_inTriangle hi (hs₀ 0) (hs₀ 1) (hs₀ 4)
  have hs : ∀ i, W i ∈ unitSquare := config_mem ha (by
    intro i
    fin_cases i
    · exact lower_sq hL.x_in
    · exact lower_sq hL.y_in
    · exact lower_sq hL.z_in
    · exact hsP
    · exact hsQ)
  exact ⟨⟨ha,hm,hmesh,hs,above_hc ha hsP p hp,above_hc ha hsQ q hq,ho⟩,hp,hq⟩

theorem Frame.transpose_ordered {p q : Location} (S : Frame h c d f X Y Z P Q p q) :
    Frame c h f d (transpose Z) (transpose Y) (transpose X) (transpose P) (transpose Q) p.transpose q.transpose ∨
    Frame c h f d (transpose Z) (transpose Y) (transpose X) (transpose Q) (transpose P) q.transpose p.transpose := by
  let T : Fin 5 → Point := transpose ∘ ![X,Y,Z,P,Q]
  have hT : 93 / 2000 ≤ minTriangleArea (config c h f d T) := by
    dsimp only [T]
    rw [minTriangleArea_transpose]
    exact S.lower.clearance
  have hM : 93 / 2000 ≤ minTriangleArea
      (config c h f d ![transpose Z,transpose Y,transpose X,transpose P,transpose Q]) :=
    min_sub hT _ ![0,1,2,3,4,7,6,5,8,9] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
  have hM' : 93 / 2000 ≤ minTriangleArea
      (config c h f d ![transpose Z,transpose Y,transpose X,transpose Q,transpose P]) :=
    min_sub hT _ ![0,1,2,3,4,7,6,5,9,8] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
  have ha := anchors_transpose S.lower.anchors
  have hmesh := reverse_mesh_transpose S.lower.lower_mesh
  have hp : InCell c h f d (transpose P) p.transpose.cell := by
    rw [Location.cell_transpose]
    exact inCell_transpose S.locP
  have hq : InCell c h f d (transpose Q) q.transpose.cell := by
    rw [Location.cell_transpose]
    exact inCell_transpose S.locQ
  have hP := unitSquare_transpose (S.lower.square 8 : P ∈ unitSquare)
  have hQ := unitSquare_transpose (S.lower.square 9 : Q ∈ unitSquare)
  have hn : sarea (0,c) (transpose P) (transpose Q) ≠ 0 :=
    sarea_ne_zero_of_min_pos ((by norm_num : (0 : ℝ) < 93/2000).trans_le hM)
      4 8 9 (by decide) (by decide) (by decide)
  rcases lt_or_gt_of_ne hn with hn | hn
  · exact Or.inl (frame_of_mesh ha hM hmesh hp hq hP hQ hn)
  · apply Or.inr
    apply frame_of_mesh ha hM' hmesh hq hp hQ hP
    rwa [sarea_swap₂₃,neg_lt_zero]

end

theorem exists_mixed_frame {h c d f : ℝ} {X : Fin 5 → Point} {p q : Location}
    (hne : p.cell ≠ q.cell) (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (config h c d f X))
    (hl : cellCount h c d f X .lower = 3)
    (hp : 0 < cellCount h c d f X p.cell) (hq : 0 < cellCount h c d f X q.cell) :
    ∃ U Y Z P Q, Frame h c d f U Y Z P Q p q ∨ Frame h c d f U Y Z P Q q p := by
  classical
  obtain ⟨i,j,k,hij,hik,hjk,he⟩ := Finset.card_eq_three.mp hl
  obtain ⟨l,hl⟩ := Finset.card_pos.mp hp
  obtain ⟨m,hm'⟩ := Finset.card_pos.mp hq
  have h₁ (r : Fin 5) (hr : r ∈ ({i,j,k} : Finset (Fin 5))) : InCell h c d f (X r) .lower :=
    mem_cellLabels.mp (he ▸ hr)
  have h₂ := mem_cellLabels.mp hl
  have h₃ := mem_cellLabels.mp hm'
  have disj {r r' : Fin 5} {u v : Cell} (ne : u ≠ v)
      (hu : InCell h c d f (X r) u) (hv : InCell h c d f (X r') v) : r ≠ r' := by
    rintro rfl
    obtain ⟨cell,hc,hu'⟩ := placement ha hs hm r
    exact ne ((hu' _ hu).trans (hu' _ hv).symm)
  have hneP : Cell.lower ≠ p.cell := by cases p <;> decide
  have hneQ : Cell.lower ≠ q.cell := by cases q <;> decide
  have nil (r : Fin 5) (hr : r ∈ ({i,j,k} : Finset (Fin 5))) : r ≠ l ∧ r ≠ m :=
    ⟨disj hneP (h₁ r hr) h₂,disj hneQ (h₁ r hr) h₃⟩
  have hlm := disj hne h₂ h₃
  obtain ⟨hil,him⟩ := nil i (by simp)
  obtain ⟨hjl,hjm⟩ := nil j (by simp)
  obtain ⟨hkl,hkm⟩ := nil k (by simp)
  let r : Fin 5 → Fin 5 := ![i,j,k,l,m]
  have hr : Function.Injective r := by
    rw [← List.nodup_ofFn]
    simp [r,List.ofFn_succ,hij,hik,hjk,hil,him,hjl,hjm,hkl,hkm,hlm]
  have heq : X ∘ r = ![X i,X j,X k,X l,X m] := by funext i; fin_cases i <;> rfl
  have hmin := hm.trans (reindex_free r hr)
  rw [heq] at hmin
  obtain ⟨U,Y,Z,hmesh,h | h⟩ := label_mesh_pair ha (h₁ i (by simp)) (h₁ j (by simp)) (h₁ k (by simp)) hmin
  · exact ⟨U,Y,Z,X l,X m,Or.inl (frame_of_mesh ha h.1 hmesh h₂ h₃ (hs l) (hs m) h.2)⟩
  · exact ⟨U,Y,Z,X m,X l,Or.inr (frame_of_mesh ha h.1 hmesh h₃ h₂ (hs m) (hs l) h.2)⟩

end Heilbronn.Ten.OneCorner.ThreeLowerSide
