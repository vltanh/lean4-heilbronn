module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Signs

/-! The exact cap catalogue for the fixed BIRR domain. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperSidePair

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

theorem capC001 (p : Setting a h b c e f X) :
    -(sarea (V 3) (V 1) (V 8)) ≤ (17730685453093/28624750000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 3 1 8 false
      [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((17730685453093/28624750000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC002 (p : Setting a h b c e f X) :
    -(sarea (V 3) (V 6) (V 8)) ≤ (66213614666233493/146644594250000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 3 6 8 false
      [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7])] ((66213614666233493/146644594250000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC003 (p : Setting a h b c e f X) :
    -(sarea (V 7) (V 8) (V 9)) ≤ (42160413476449159319947/242491764425491273000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 7 8 9 false
      [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((42160413476449159319947/242491764425491273000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC004 (p : Setting a h b c e f X) :
    sarea (V 2) (V 3) (V 1) ≤ (5123/10000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 3 1 true
      [(1,[2, 5]), (-1,[1, 5])] ((5123/10000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC005 (p : Setting a h b c e f X) :
    sarea (V 2) (V 4) (V 1) ≤ (9903559/10000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 4 1 true
      [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((9903559/10000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC006 (p : Setting a h b c e f X) :
    -(sarea (V 2) (V 4) (V 8)) ≤ (33311536243/51230000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 4 8 false
      [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((33311536243/51230000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC007 (p : Setting a h b c e f X) :
    -(sarea (V 2) (V 5) (V 8)) ≤ (8963/10000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 5 8 false
      [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((8963/10000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC008 (p : Setting a h b c e f X) :
    -(sarea (V 2) (V 1) (V 8)) ≤ (1061616851941/1144990000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 1 8 false
      [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((1061616851941/1144990000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC009 (p : Setting a h b c e f X) :
    -(sarea (V 2) (V 6) (V 8)) ≤ (1614143075756399/2526093666250000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 6 8 false
      [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7])] ((1614143075756399/2526093666250000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC010 (p : Setting a h b c e f X) :
    -(sarea (V 3) (V 4) (V 8)) ≤ (425542517939/1280750000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 3 4 8 false
      [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((425542517939/1280750000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC011 (p : Setting a h b c e f X) :
    -(sarea (V 3) (V 5) (V 8)) ≤ (1052914223723/1789046875000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 3 5 8 false
      [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((1052914223723/1789046875000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC012 (p : Setting a h b c e f X) :
    -(sarea (V 1) (V 8) (V 9)) ≤ (82452851856455649001/413089442311150000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 1 8 9 false
      [(-1,[10, 13]), (1,[5, 10]), (1,[11, 12]), (-1,[5, 12])] ((82452851856455649001/413089442311150000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC013 (p : Setting a h b c e f X) :
    sarea (V 5) (V 1) (V 6) ≤ (12021371561063/24860297000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 5 1 6 true
      [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((12021371561063/24860297000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC014 (p : Setting a h b c e f X) :
    sarea (V 0) (V 5) (V 1) ≤ (322861/640375) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 5 1 true
      [(1,[4, 5]), (-1,[0, 4])] ((322861/640375))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC015 (p : Setting a h b c e f X) :
    sarea (V 2) (V 5) (V 1) ≤ (77/125) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 5 1 true
      [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((77/125))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC016 (p : Setting a h b c e f X) :
    sarea (V 0) (V 2) (V 8) ≤ (23259798835491/40647145000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 2 8 true
      [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((23259798835491/40647145000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC017 (p : Setting a h b c e f X) :
    -(sarea (V 2) (V 7) (V 8)) ≤ (174239288766899/214807390000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 7 8 false
      [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9])] ((174239288766899/214807390000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC018 (p : Setting a h b c e f X) :
    -(sarea (V 3) (V 7) (V 8)) ≤ (260683245673673/480094307000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 3 7 8 false
      [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((260683245673673/480094307000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC019 (p : Setting a h b c e f X) :
    sarea (V 4) (V 1) (V 8) ≤ (751411663/1024600000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 4 1 8 true
      [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((751411663/1024600000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC020 (p : Setting a h b c e f X) :
    sarea (V 5) (V 1) (V 8) ≤ (3391848256/6163609375) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 5 1 8 true
      [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((3391848256/6163609375))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC021 (p : Setting a h b c e f X) :
    sarea (V 4) (V 6) (V 8) ≤ (16552369677919/26245129000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 4 6 8 true
      [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10])] ((16552369677919/26245129000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC022 (p : Setting a h b c e f X) :
    sarea (V 0) (V 3) (V 1) ≤ (322861/640375) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 3 1 true
      [(1,[2, 5]), (-1,[0, 2])] ((322861/640375))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC023 (p : Setting a h b c e f X) :
    sarea (V 0) (V 4) (V 1) ≤ (4193/5123) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 4 1 true
      [(1,[5]), (-1,[0])] ((4193/5123))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC024 (p : Setting a h b c e f X) :
    -(sarea (V 0) (V 1) (V 8)) ≤ (4193/5123) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 1 8 false
      [(1,[5, 10]), (-1,[0, 10])] ((4193/5123))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC025 (p : Setting a h b c e f X) :
    -(sarea (V 6) (V 7) (V 8)) ≤ (2657710560966274817/4236764297034500000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 6 7 8 false
      [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10])] ((2657710560966274817/4236764297034500000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC026 (p : Setting a h b c e f X) :
    sarea (V 4) (V 5) (V 1) ≤ (1996715486/10783609375) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 4 5 1 true
      [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((1996715486/10783609375))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC027 (p : Setting a h b c e f X) :
    sarea (V 4) (V 5) (V 8) ≤ (33716509393/51230000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 4 5 8 true
      [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((33716509393/51230000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC028 (p : Setting a h b c e f X) :
    sarea (V 0) (V 2) (V 4) ≤ (43477363/64397000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 2 4 true
      [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((43477363/64397000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC029 (p : Setting a h b c e f X) :
    sarea (V 0) (V 3) (V 5) ≤ (77/125) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 3 5 true
      [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((77/125))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC030 (p : Setting a h b c e f X) :
    -(sarea (V 0) (V 5) (V 8)) ≤ (4193/5123) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 5 8 false
      [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((4193/5123))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC031 (p : Setting a h b c e f X) :
    sarea (V 0) (V 4) (V 5) ≤ (34759349289/45917449000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 4 5 true
      [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((34759349289/45917449000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC032 (p : Setting a h b c e f X) :
    -(sarea (V 0) (V 4) (V 8)) ≤ (3716561/5123000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 4 8 false
      [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((3716561/5123000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC033 (p : Setting a h b c e f X) :
    sarea (V 6) (V 8) (V 9) ≤ (4632616304183636656133/17325188401648329125000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 6 8 9 true
      [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12])] ((4632616304183636656133/17325188401648329125000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC034 (p : Setting a h b c e f X) :
    sarea (V 0) (V 2) (V 1) ≤ (893109/4646561) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 2 1 true
      [(1,[1, 5]), (-1,[0, 1])] ((893109/4646561))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC035 (p : Setting a h b c e f X) :
    sarea (V 0) (V 3) (V 8) ≤ (445132103342243/1016178625000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 3 8 true
      [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((445132103342243/1016178625000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC036 (p : Setting a h b c e f X) :
    sarea (V 2) (V 4) (V 5) ≤ (8963/10000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 4 5 true
      [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((8963/10000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC037 (p : Setting a h b c e f X) :
    sarea (V 1) (V 6) (V 8) ≤ (1697845810031659129/2459523134761000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 1 6 8 true
      [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10])] ((1697845810031659129/2459523134761000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC038 (p : Setting a h b c e f X) :
    sarea (V 2) (V 3) (V 4) ≤ (4646561/10000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 3 4 true
      [(1,[2, 3]), (-1,[1, 3])] ((4646561/10000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC039 (p : Setting a h b c e f X) :
    sarea (V 4) (V 1) (V 9) ≤ (16865932234155493/25254596950000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 4 1 9 true
      [(-1,[13]), (-1,[5, 12]), (1,[5]), (1,[3, 12])] ((16865932234155493/25254596950000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC040 (p : Setting a h b c e f X) :
    -(sarea (V 0) (V 7) (V 8)) ≤ (3716561/5123000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 7 8 false
      [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((3716561/5123000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC041 (p : Setting a h b c e f X) :
    sarea (V 3) (V 4) (V 5) ≤ (13367777/15625000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 3 4 5 true
      [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((13367777/15625000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC042 (p : Setting a h b c e f X) :
    sarea (V 7) (V 8) (V 9) ≤ (935133289866692779/3381844310296375000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 7 8 9 true
      [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12])] ((935133289866692779/3381844310296375000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC043 (p : Setting a h b c e f X) :
    sarea (V 0) (V 3) (V 4) ≤ (7016953/8875000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 3 4 true
      [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((7016953/8875000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC044 (p : Setting a h b c e f X) :
    sarea (V 0) (V 8) (V 9) ≤ (251612522939/806545268375) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 8 9 true
      [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((251612522939/806545268375))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC045 (p : Setting a h b c e f X) :
    sarea (V 2) (V 3) (V 5) ≤ (5123/10000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 3 5 true
      [(1,[2]), (-1,[1])] ((5123/10000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC046 (p : Setting a h b c e f X) :
    sarea (V 2) (V 3) (V 7) ≤ (4646561/10000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 3 7 true
      [(1,[2, 9]), (-1,[1, 9])] ((4646561/10000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC047 (p : Setting a h b c e f X) :
    sarea (V 2) (V 3) (V 8) ≤ (279/2000) := by
  have hb := p.bottom_ear_ceiling
  norm_num [sixConfig,nConfig,sarea] at hb ⊢
  linarith only [hb]

theorem capC048 (p : Setting a h b c e f X) :
    sarea (V 3) (V 5) (V 1) ≤ (77/125) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 3 5 1 true
      [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((77/125))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC049 (p : Setting a h b c e f X) :
    sarea (V 1) (V 8) (V 9) ≤ (3505826817068943/12904724294000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 1 8 9 true
      [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((3505826817068943/12904724294000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC050 (p : Setting a h b c e f X) :
    sarea (V 3) (V 4) (V 1) ≤ (237398407/250000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 3 4 1 true
      [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((237398407/250000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC051 (p : Setting a h b c e f X) :
    -(sarea (V 2) (V 5) (V 9)) ≤ (87073/110000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 5 9 false
      [(-1,[4, 13]), (1,[1, 13]), (1,[12]), (-1,[1])] ((87073/110000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC052 (p : Setting a h b c e f X) :
    -(sarea (V 2) (V 1) (V 9)) ≤ (663395231033/787180625000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 1 9 false
      [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((663395231033/787180625000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC053 (p : Setting a h b c e f X) :
    sarea (V 4) (V 5) (V 6) ≤ (1444058097206471/2067521128750000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 4 5 6 true
      [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((1444058097206471/2067521128750000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC054 (p : Setting a h b c e f X) :
    sarea (V 5) (V 6) (V 8) ≤ (5910719032513459/8473528594069000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 5 6 8 true
      [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((5910719032513459/8473528594069000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC055 (p : Setting a h b c e f X) :
    -(sarea (V 0) (V 5) (V 9)) ≤ (182980310857/252545969500) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 5 9 false
      [(-1,[4, 13]), (1,[0, 4]), (1,[12]), (-1,[0, 12])] ((182980310857/252545969500))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC056 (p : Setting a h b c e f X) :
    -(sarea (V 0) (V 1) (V 9)) ≤ (5161583/7044125) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 1 9 false
      [(1,[5, 12]), (-1,[0, 12])] ((5161583/7044125))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC057 (p : Setting a h b c e f X) :
    sarea (V 3) (V 5) (V 6) ≤ (2486447/5123000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 3 5 6 true
      [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((2486447/5123000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC058 (p : Setting a h b c e f X) :
    sarea (V 5) (V 1) (V 9) ≤ (297140336344849/607688739109375) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 5 1 9 true
      [(-1,[4, 13]), (-1,[5, 12]), (1,[4, 5]), (1,[12])] ((297140336344849/607688739109375))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC059 (p : Setting a h b c e f X) :
    sarea (V 0) (V 2) (V 5) ≤ (2063683/4437500) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 2 5 true
      [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((2063683/4437500))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC060 (p : Setting a h b c e f X) :
    -(sarea (V 3) (V 5) (V 9)) ≤ (22417750204943/39359031250000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 3 5 9 false
      [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((22417750204943/39359031250000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC061 (p : Setting a h b c e f X) :
    -(sarea (V 4) (V 8) (V 9)) ≤ (31/200) := by
  have hb := p.fan_ceiling.2.1
  change sarea (V 8) (V 4) (V 9) ≤ 31/200 at hb
  unfold sarea at hb ⊢
  nlinarith only [hb]

theorem capC062 (p : Setting a h b c e f X) :
    sarea (V 0) (V 2) (V 9) ≤ (473296919240529/894237190000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 2 9 true
      [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((473296919240529/894237190000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC063 (p : Setting a h b c e f X) :
    -(sarea (V 2) (V 6) (V 9)) ≤ (19982096006443189661/35579307548083750000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 6 9 false
      [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((19982096006443189661/35579307548083750000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC064 (p : Setting a h b c e f X) :
    sarea (V 0) (V 4) (V 6) ≤ (4160554973356841/9056551012239500) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 4 6 true
      [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((4160554973356841/9056551012239500))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC065 (p : Setting a h b c e f X) :
    -(sarea (V 0) (V 6) (V 8)) ≤ (26471051/49308875) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 6 8 false
      [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10])] ((26471051/49308875))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC066 (p : Setting a h b c e f X) :
    sarea (V 2) (V 4) (V 6) ≤ (230475410760667/357785197000000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 4 6 true
      [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((230475410760667/357785197000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC067 (p : Setting a h b c e f X) :
    sarea (V 2) (V 5) (V 6) ≤ (16905616233437/44723149625000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 2 5 6 true
      [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((16905616233437/44723149625000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC068 (p : Setting a h b c e f X) :
    sarea (V 3) (V 4) (V 6) ≤ (56493656141/78894200000) := by
  have hbox := p.initialBox_holds
  have hb := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 3 4 6 true
      [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((56493656141/78894200000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num at hb ⊢
  exact hb

theorem capC000 (p : Setting a h b c e f X) :
    -(sarea (V 3) (V 4) (V 8)) ≤ (341/1000) := by
  have hb := p.outer_ceiling
  change sarea (V 4) (V 3) (V 8) < 341/1000 at hb
  unfold sarea at hb ⊢
  nlinarith only [hb]

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
