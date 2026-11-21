module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Costs

/-! The exact cap catalogue for the fixed IIRR domain. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperPairSidePair

open Cover SignTrace IntervalCertificate Normalization
open TwoLowerSide (vertices physical triangleTests_sound)
open UpperSidePairTop (coords unsigned_le_of_corners)
open OneCorner.LowerCentralSidePair (Domain)
open OneCorner.Pentagon (triangleCost quadCost)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => coords a h b c e f X

theorem capC001 (p : Placement a h b c e f X) :
    -(sarea (V 3) (V 6) (V 8)) ≤ (453670419089/658301000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 3 6 8 false
      [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7])] ((453670419089/658301000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC002 (p : Placement a h b c e f X) :
    sarea (V 4) (V 1) (V 8) ≤ (751411663/1024600000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 4 1 8 true
      [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((751411663/1024600000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC003 (p : Placement a h b c e f X) :
    sarea (V 4) (V 1) (V 9) ≤ (68189700886603/101018387800000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 4 1 9 true
      [(-1,[13]), (-1,[5, 12]), (1,[5]), (1,[3, 12])] ((68189700886603/101018387800000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC004 (p : Placement a h b c e f X) :
    sarea (V 0) (V 2) (V 4) ≤ (43477363/64397000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 2 4 true
      [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((43477363/64397000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC005 (p : Placement a h b c e f X) :
    sarea (V 4) (V 5) (V 8) ≤ (33716509393/51230000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 4 5 8 true
      [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((33716509393/51230000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC006 (p : Placement a h b c e f X) :
    sarea (V 4) (V 5) (V 9) ≤ (342625862723/563530000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 4 5 9 true
      [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((342625862723/563530000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC007 (p : Placement a h b c e f X) :
    sarea (V 0) (V 3) (V 8) ≤ (768362207/1393375000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 3 8 true
      [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((768362207/1393375000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC008 (p : Placement a h b c e f X) :
    sarea (V 0) (V 4) (V 5) ≤ (34759349289/45917449000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 4 5 true
      [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((34759349289/45917449000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC009 (p : Placement a h b c e f X) :
    sarea (V 2) (V 4) (V 5) ≤ (8963/10000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 4 5 true
      [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((8963/10000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC010 (p : Placement a h b c e f X) :
    -(sarea (V 2) (V 1) (V 8)) ≤ (1482528013/1570000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 1 8 false
      [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((1482528013/1570000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC011 (p : Placement a h b c e f X) :
    -(sarea (V 3) (V 4) (V 8)) ≤ (341/1000) := by
  have hb := p.outer_ceiling
  change sarea (V 4) (V 3) (V 8) < 341/1000 at hb
  unfold sarea at hb ⊢
  nlinarith only [hb]

theorem capC012 (p : Placement a h b c e f X) :
    -(sarea (V 3) (V 5) (V 8)) ≤ (1180877267/1570000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 3 5 8 false
      [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((1180877267/1570000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC013 (p : Placement a h b c e f X) :
    -(sarea (V 3) (V 1) (V 8)) ≤ (31405357/39250000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 3 1 8 false
      [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((31405357/39250000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC014 (p : Placement a h b c e f X) :
    -(sarea (V 4) (V 8) (V 9)) ≤ (31/200) := by
  have hb := p.fan_ceiling.2.1
  change sarea (V 8) (V 4) (V 9) ≤ 31/200 at hb
  unfold sarea at hb ⊢
  nlinarith only [hb]

theorem capC015 (p : Placement a h b c e f X) :
    sarea (V 0) (V 2) (V 8) ≤ (8211687447/13933750000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 2 8 true
      [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((8211687447/13933750000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC016 (p : Placement a h b c e f X) :
    -(sarea (V 3) (V 7) (V 8)) ≤ (453670419089/658301000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 3 7 8 false
      [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((453670419089/658301000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC017 (p : Placement a h b c e f X) :
    sarea (V 0) (V 3) (V 4) ≤ (7016953/8875000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 3 4 true
      [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((7016953/8875000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC018 (p : Placement a h b c e f X) :
    sarea (V 0) (V 3) (V 1) ≤ (322861/640375) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 3 1 true
      [(1,[2, 5]), (-1,[0, 2])] ((322861/640375))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC019 (p : Placement a h b c e f X) :
    sarea (V 0) (V 4) (V 1) ≤ (4193/5123) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 4 1 true
      [(1,[5]), (-1,[0])] ((4193/5123))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC020 (p : Placement a h b c e f X) :
    -(sarea (V 0) (V 5) (V 8)) ≤ (4193/5123) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 5 8 false
      [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((4193/5123))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC021 (p : Placement a h b c e f X) :
    sarea (V 2) (V 4) (V 1) ≤ (9903559/10000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 4 1 true
      [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((9903559/10000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC022 (p : Placement a h b c e f X) :
    -(sarea (V 2) (V 5) (V 8)) ≤ (8963/10000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 5 8 false
      [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((8963/10000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC023 (p : Placement a h b c e f X) :
    sarea (V 3) (V 4) (V 5) ≤ (8713481/10000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 3 4 5 true
      [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((8713481/10000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC024 (p : Placement a h b c e f X) :
    sarea (V 3) (V 4) (V 1) ≤ (241351/250000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 3 4 1 true
      [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((241351/250000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC025 (p : Placement a h b c e f X) :
    sarea (V 4) (V 7) (V 8) ≤ (13812825666721/21480739000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 4 7 8 true
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((13812825666721/21480739000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC026 (p : Placement a h b c e f X) :
    sarea (V 2) (V 3) (V 4) ≤ (4646561/10000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 3 4 true
      [(1,[2, 3]), (-1,[1, 3])] ((4646561/10000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC027 (p : Placement a h b c e f X) :
    sarea (V 2) (V 3) (V 5) ≤ (5123/10000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 3 5 true
      [(1,[2]), (-1,[1])] ((5123/10000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC028 (p : Placement a h b c e f X) :
    sarea (V 4) (V 5) (V 1) ≤ (2023/8963) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 4 5 1 true
      [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((2023/8963))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC029 (p : Placement a h b c e f X) :
    sarea (V 2) (V 5) (V 1) ≤ (77/125) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 5 1 true
      [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((77/125))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC030 (p : Placement a h b c e f X) :
    sarea (V 0) (V 2) (V 5) ≤ (2063683/4437500) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 2 5 true
      [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((2063683/4437500))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC031 (p : Placement a h b c e f X) :
    -(sarea (V 0) (V 4) (V 8)) ≤ (3716561/5123000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 4 8 false
      [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((3716561/5123000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC032 (p : Placement a h b c e f X) :
    sarea (V 3) (V 8) (V 9) ≤ (31/200) := by
  have hb := p.fan_ceiling.1
  change sarea (V 3) (V 8) (V 9) ≤ 31/200 at hb
  unfold sarea at hb ⊢
  nlinarith only [hb]

theorem capC033 (p : Placement a h b c e f X) :
    -(sarea (V 5) (V 8) (V 9)) ≤ (30693425739761/88474210000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 5 8 9 false
      [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((30693425739761/88474210000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC034 (p : Placement a h b c e f X) :
    sarea (V 0) (V 3) (V 5) ≤ (77/125) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 3 5 true
      [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((77/125))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC035 (p : Placement a h b c e f X) :
    sarea (V 0) (V 5) (V 1) ≤ (322861/640375) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 5 1 true
      [(1,[4, 5]), (-1,[0, 4])] ((322861/640375))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC036 (p : Placement a h b c e f X) :
    -(sarea (V 0) (V 1) (V 8)) ≤ (4193/5123) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 1 8 false
      [(1,[5, 10]), (-1,[0, 10])] ((4193/5123))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC037 (p : Placement a h b c e f X) :
    sarea (V 3) (V 5) (V 1) ≤ (77/125) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 3 5 1 true
      [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((77/125))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC038 (p : Placement a h b c e f X) :
    sarea (V 5) (V 1) (V 8) ≤ (678253387/1147936225) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 5 1 8 true
      [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((678253387/1147936225))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC039 (p : Placement a h b c e f X) :
    sarea (V 5) (V 1) (V 9) ≤ (32733382129/63136492375) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 5 1 9 true
      [(-1,[4, 13]), (-1,[5, 12]), (1,[4, 5]), (1,[12])] ((32733382129/63136492375))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC040 (p : Placement a h b c e f X) :
    sarea (V 2) (V 3) (V 1) ≤ (5123/10000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 3 1 true
      [(1,[2, 5]), (-1,[1, 5])] ((5123/10000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC041 (p : Placement a h b c e f X) :
    -(sarea (V 2) (V 7) (V 8)) ≤ (174239288766899/214807390000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 7 8 false
      [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9])] ((174239288766899/214807390000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC042 (p : Placement a h b c e f X) :
    sarea (V 2) (V 3) (V 6) ≤ (4646561/10000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 3 6 true
      [(1,[2, 7]), (-1,[1, 7])] ((4646561/10000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC043 (p : Placement a h b c e f X) :
    -(sarea (V 2) (V 6) (V 8)) ≤ (174239288766899/214807390000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 6 8 false
      [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7])] ((174239288766899/214807390000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC044 (p : Placement a h b c e f X) :
    -(sarea (V 0) (V 6) (V 8)) ≤ (3716561/5123000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 6 8 false
      [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10])] ((3716561/5123000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC045 (p : Placement a h b c e f X) :
    sarea (V 0) (V 2) (V 1) ≤ (893109/4646561) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 2 1 true
      [(1,[1, 5]), (-1,[0, 1])] ((893109/4646561))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC046 (p : Placement a h b c e f X) :
    sarea (V 0) (V 2) (V 6) ≤ (39860139067/64397000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 2 6 true
      [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6])] ((39860139067/64397000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC047 (p : Placement a h b c e f X) :
    sarea (V 0) (V 3) (V 6) ≤ (10429501/14200000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 3 6 true
      [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((10429501/14200000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC048 (p : Placement a h b c e f X) :
    sarea (V 4) (V 6) (V 8) ≤ (13812825666721/21480739000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 4 6 8 true
      [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10])] ((13812825666721/21480739000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC049 (p : Placement a h b c e f X) :
    sarea (V 2) (V 3) (V 8) ≤ (372180827/1570000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 3 8 true
      [(1,[2, 11]), (-1,[1, 11])] ((372180827/1570000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC050 (p : Placement a h b c e f X) :
    -(sarea (V 2) (V 4) (V 8)) ≤ (33311536243/51230000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 4 8 false
      [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((33311536243/51230000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC051 (p : Placement a h b c e f X) :
    sarea (V 6) (V 7) (V 8) ≤ (13812825666721/21480739000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 6 7 8 true
      [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10])] ((13812825666721/21480739000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC052 (p : Placement a h b c e f X) :
    -(sarea (V 3) (V 5) (V 9)) ≤ (5765977193/8635000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 3 5 9 false
      [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((5765977193/8635000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC053 (p : Placement a h b c e f X) :
    sarea (V 0) (V 3) (V 9) ≤ (3165732607/6130850000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 3 9 true
      [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((3165732607/6130850000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC054 (p : Placement a h b c e f X) :
    sarea (V 2) (V 3) (V 9) ≤ (2382046433/8635000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 3 9 true
      [(1,[2, 13]), (-1,[1, 13])] ((2382046433/8635000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC055 (p : Placement a h b c e f X) :
    -(sarea (V 2) (V 1) (V 9)) ≤ (7317405427/8635000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 1 9 false
      [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((7317405427/8635000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC056 (p : Placement a h b c e f X) :
    -(sarea (V 3) (V 1) (V 9)) ≤ (156203803/215875000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 3 1 9 false
      [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((156203803/215875000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC057 (p : Placement a h b c e f X) :
    -(sarea (V 2) (V 5) (V 9)) ≤ (87073/110000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 5 9 false
      [(-1,[4, 13]), (1,[1, 13]), (1,[12]), (-1,[1])] ((87073/110000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC058 (p : Placement a h b c e f X) :
    -(sarea (V 0) (V 5) (V 9)) ≤ (182980310857/252545969500) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 5 9 false
      [(-1,[4, 13]), (1,[0, 4]), (1,[12]), (-1,[0, 12])] ((182980310857/252545969500))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC059 (p : Placement a h b c e f X) :
    sarea (V 0) (V 8) (V 9) ≤ (1578991433/4423710500) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 8 9 true
      [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((1578991433/4423710500))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC060 (p : Placement a h b c e f X) :
    sarea (V 5) (V 1) (V 7) ≤ (26166299383/45917449000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 5 1 7 true
      [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8])] ((26166299383/45917449000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC061 (p : Placement a h b c e f X) :
    -(sarea (V 0) (V 1) (V 9)) ≤ (5161583/7044125) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 1 9 false
      [(1,[5, 12]), (-1,[0, 12])] ((5161583/7044125))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC062 (p : Placement a h b c e f X) :
    sarea (V 2) (V 3) (V 8) ≤ (279/2000) := by
  have hb := p.bottom_ear_ceiling
  norm_num [sixConfig,nConfig,sarea] at hb ⊢
  linarith only [hb]

theorem capC063 (p : Placement a h b c e f X) :
    sarea (V 5) (V 7) (V 8) ≤ (24560301609177923/33724760230000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 5 7 8 true
      [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10])] ((24560301609177923/33724760230000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC064 (p : Placement a h b c e f X) :
    sarea (V 5) (V 8) (V 9) ≤ (12096100910929/44237105000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 5 8 9 true
      [(1,[10, 13]), (-1,[10]), (-1,[4, 13]), (-1,[11, 12]), (1,[4, 11]), (1,[12])] ((12096100910929/44237105000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC065 (p : Placement a h b c e f X) :
    sarea (V 0) (V 2) (V 9) ≤ (654699218697/1226170000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 2 9 true
      [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((654699218697/1226170000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
