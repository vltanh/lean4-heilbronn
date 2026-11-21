module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.TriangleBounds

/-!
# Connector, ear, and center bounds at the ten-point floor
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoThreeTwo

open Nine.TypeII Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)

structure MeshBounds (F : Frame) : Prop where
  ears : sarea ptD F.B F.Z ≤ 1 - (3927 / 500) * σ ∧ sarea ptC ptD F.Y ≤ 1 - (3927 / 500) * σ
  connectors : (2427 / 500) * σ ≤ sarea ptD F.Z F.Y + sarea F.B F.X F.Z + sarea ptC F.Y F.X
  center : sarea F.Z F.X F.Y ≤ 8 * σ / 5
  gapX : 2 * σ ≤ F.Y.2 - F.X.2
  gapZ : 2 * σ ≤ F.Y.2 - F.Z.2
  horizontalY : 3 * σ + F.b * σ ≤ F.Y.1 ∧ F.Y.1 ≤ 1 - 4 * σ + F.b * σ
  verticalY : (730 / 1000 : ℝ) ≤ F.Y.2 ∧ F.Y.2 ≤ 907 / 1000

namespace Frame

variable (F : Frame)

theorem mesh_bounds : MeshBounds F := by
  obtain ⟨dbz, bcx, cdy, dzy, bxz, cyx, zxy, dzx, bxy, cyz, dxy, byz, czx⟩ := mesh_ccw F.dbc_pos F.mesh
  let a := sarea ptD F.Z F.Y
  let b := sarea F.B F.X F.Z
  let c := sarea ptC F.Y F.X
  let k := sarea F.Z F.X F.Y
  let u := sarea ptD F.B F.Z
  let v := sarea F.B ptC F.X
  let w := sarea ptC ptD F.Y
  let A := sarea ptD F.Z F.X
  let B := sarea F.B F.X F.Y
  let C := sarea ptC F.Y F.Z
  let D := sarea ptD F.X F.Y
  let E := sarea F.B F.Y F.Z
  let G := sarea ptC F.Z F.X
  have ha : σ ≤ a := F.signed 0 7 6 dzy
  have hb : σ ≤ b := F.signed 3 5 7 bxz
  have hc : σ ≤ c := F.signed 1 6 5 cyx
  have hk : σ ≤ k := F.signed 7 5 6 zxy
  have hu : σ ≤ u := F.signed 0 3 7 dbz
  have hv : σ ≤ v := F.signed 3 1 5 bcx
  have hw : σ ≤ w := F.signed 1 0 6 cdy
  have hA : σ ≤ A := F.signed 0 7 5 dzx
  have hB : σ ≤ B := F.signed 3 5 6 bxy
  have hC : σ ≤ C := F.signed 1 6 7 cyz
  have hD : σ ≤ D := F.signed 0 5 6 dxy
  have hE : σ ≤ E := F.signed 3 6 7 byz
  have hG : σ ≤ G := F.signed 1 7 5 czx
  have hsum : u + v + w + a + b + c + k = 1 := by
    rw [← F.dbc]
    unfold u v w a b c k sarea
    ring
  obtain ⟨c₁, c₂, c₃⟩ := mesh_connector_identities ptD F.B ptC F.X F.Y F.Z
  obtain ⟨p₁, p₂, p₃⟩ := mesh_plucker_identities ptD F.B ptC F.X F.Y F.Z
  change a = A + D - k at c₁
  change b = B + E - k at c₂
  change c = C + G - k at c₃
  change u * k = a * b - A * E at p₁
  change v * k = b * c - B * G at p₂
  change w * k = c * a - C * D at p₃
  let S := a + b + c
  have Smin : 3 * σ ≤ S := by unfold S; linarith only [ha, hb, hc]
  have hineq : 6 * σ * k + σ * S - 3 * σ ^ 2 ≤ S ^ 2 / 3 := by
    have q₁ := mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hE)
    have q₂ := mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hG)
    have q₃ := mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hD)
    have ple := mul_le_mul_of_nonneg_right (show 3 * σ ≤ u + v + w by linarith only [hu, hv, hw])
      ((by norm_num : (0 : ℝ) ≤ σ).trans hk)
    have q := sq_nonneg (a - b)
    have r := sq_nonneg (b - c)
    have t := sq_nonneg (c - a)
    unfold S
    linarith only [c₁, c₂, c₃, p₁, p₂, p₃, q₁, q₂, q₃, ple, q, r, t]
  have sLo : (2427 / 500) * σ ≤ S := by
    by_contra! hn
    let L := (2427 / 500) * σ
    have eq := mul_nonneg (sub_nonneg.mpr hn.le) (show 0 ≤ L + S - 3 * σ by unfold L; linarith only [Smin])
    have f : L ^ 2 / 3 - σ * L < 3 * σ ^ 2 := by norm_num [L]
    linarith only [eq, f, hineq, hk]
  have kc : k ≤ 8 * σ / 5 := by
    by_contra! hn
    let M := 1 - 3 * σ - 8 * σ / 5
    have sHi : S ≤ M := by unfold S M; linarith only [hsum, hu, hv, hw, hn]
    have q := mul_nonneg (sub_nonneg.mpr sHi) (show 0 ≤ M + S - 3 * σ by unfold M; linarith only [Smin])
    have f : M ^ 2 / 3 - σ * M + 3 * σ ^ 2 < 6 * σ * (8 * σ / 5) := by norm_num [M]
    linarith only [q, f, hineq, hn]
  have earU : u ≤ 1 - (3927 / 500) * σ := by unfold S at sLo; linarith only [sLo, hsum, hv, hw, hk]
  have earW : w ≤ 1 - (3927 / 500) * σ := by unfold S at sLo; linarith only [sLo, hsum, hu, hv, hk]
  have gapX : 2 * σ ≤ F.Y.2 - F.X.2 := by
    have e : c + D = F.Y.2 - F.X.2 := by unfold c D ptC ptD sarea; ring
    linarith only [hc, hD, e]
  have gapZ : 2 * σ ≤ F.Y.2 - F.Z.2 := by
    have e : a + C = F.Y.2 - F.Z.2 := by unfold a C ptC ptD sarea; ring
    linarith only [ha, hC, e]
  have dby := F.one_inside 0 3 6 7 (inside_ccw F.mesh.2.1 F.centralY.1)
  have bcy := F.one_inside 3 1 6 5 (inside_ccw F.mesh.2.2.1 F.centralY.2.1)
  change 3 * σ ≤ sarea ptD F.B F.Y at dby
  change 3 * σ ≤ sarea F.B ptC F.Y at bcy
  rw [show sarea ptD F.B F.Y = F.Y.1 - F.b * (1 - F.Y.2) by unfold Frame.B ptB ptD sarea; ring] at dby
  rw [show sarea F.B ptC F.Y = 1 - F.Y.1 - (1 - F.b) * (1 - F.Y.2) by unfold Frame.B ptB ptC sarea; ring] at bcy
  have ew : w = 1 - F.Y.2 := by unfold w ptC ptD sarea; ring
  have earWorig := earW
  rw [ew] at hw earW
  have a₁ := mul_le_mul_of_nonneg_left hw F.bottom_pos.le
  have a₂ := mul_le_mul_of_nonneg_left hw (show 0 ≤ 1 - F.b by linarith only [F.bottom_half])
  exact ⟨⟨earU, earWorig⟩, sLo, kc, gapX, gapZ,
    ⟨by linarith only [a₁, dby], by linarith only [a₂, bcy]⟩,
    ⟨by linarith only [earW], by linarith only [hw]⟩⟩

end Frame

end Heilbronn.Ten.AdjacentCorners.TwoThreeTwo
