module

public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.CaseData
public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Tables1
public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Tables2
public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Tables3
public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Tables4

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerBothSides

open Cover SignTrace
open TwoLowerSideTop (Endpoints Box unitCoordinates unit_mem)
def factorsAt : ℕ → List Factor
  | 0 => factorsURL
  | 1 => factorsRULmmm
  | 2 => factorsRULmmpmm
  | 3 => factorsRULmmpmp
  | 4 => factorsRULmmpp
  | 5 => factorsRULmp
  | 6 => factorsRULpmmm
  | 7 => factorsRULpmmp
  | 8 => factorsRULpmpmm
  | 9 => factorsRULpmpmpm
  | 11 => factorsRULpmpmppmpmmm
  | 12 => factorsRULpmpmppmpmmpm
  | 14 => factorsRULpmpmppmpmmpppm
  | 15 => factorsRULpmpmppmpmmpppp
  | 16 => factorsRULpmpmppmpmp
  | 17 => factorsRULpmpmppmpp
  | 18 => factorsRULpmpmppp
  | 19 => factorsRULpmpp
  | 20 => factorsRULpp
  | 21 => factorsRLU
  | _ => []

def boundsAt : ℕ → Endpoints
  | 0 => boundsURL
  | 1 => boundsRULmmm
  | 2 => boundsRULmmpmm
  | 3 => boundsRULmmpmp
  | 4 => boundsRULmmpp
  | 5 => boundsRULmp
  | 6 => boundsRULpmmm
  | 7 => boundsRULpmmp
  | 8 => boundsRULpmpmm
  | 9 => boundsRULpmpmpm
  | 11 => boundsRULpmpmppmpmmm
  | 12 => boundsRULpmpmppmpmmpm
  | 14 => boundsRULpmpmppmpmmpppm
  | 15 => boundsRULpmpmppmpmmpppp
  | 16 => boundsRULpmpmppmpmp
  | 17 => boundsRULpmpmppmpp
  | 18 => boundsRULpmpmppp
  | 19 => boundsRULpmpp
  | 20 => boundsRULpp
  | 21 => boundsRLU
  | _ => fun _ => (0,1)

theorem widthAt (l i : ℕ) : (boundsAt l i).1 < (boundsAt l i).2 := by
  match l with
  | 0 => exact widthURL i
  | 1 => exact widthRULmmm i
  | 2 => exact widthRULmmpmm i
  | 3 => exact widthRULmmpmp i
  | 4 => exact widthRULmmpp i
  | 5 => exact widthRULmp i
  | 6 => exact widthRULpmmm i
  | 7 => exact widthRULpmmp i
  | 8 => exact widthRULpmpmm i
  | 9 => exact widthRULpmpmpm i
  | 11 => exact widthRULpmpmppmpmmm i
  | 12 => exact widthRULpmpmppmpmmpm i
  | 14 => exact widthRULpmpmppmpmmpppm i
  | 15 => exact widthRULpmpmppmpmmpppp i
  | 16 => exact widthRULpmpmppmpmp i
  | 17 => exact widthRULpmpmppmpp i
  | 18 => exact widthRULpmpmppp i
  | 19 => exact widthRULpmpp i
  | 20 => exact widthRULpp i
  | 21 => exact widthRLU i
  | 10 | 13 | _ + 22 => norm_num [boundsAt]

theorem polynomial_false (l : ℕ) {z : ℕ → ℝ} (hb : Box (boundsAt l) z)
    (hn : ∀ f ∈ factorsAt l, 0 ≤ (f.expr (modelAt l) (boundsAt l)).eval (unitCoordinates (boundsAt l) z))
    (hPoly : meshClosure l = none) (hl : l < 22) : False := by
  match l with
  | 0 => exact rowURL_false hb hn
  | 1 => exact rowRULmmm_false hb hn
  | 2 => exact rowRULmmpmm_false hb hn
  | 3 => exact rowRULmmpmp_false hb hn
  | 4 => exact rowRULmmpp_false hb hn
  | 5 => exact rowRULmp_false hb hn
  | 6 => exact rowRULpmmm_false hb hn
  | 7 => exact rowRULpmmp_false hb hn
  | 8 => exact rowRULpmpmm_false hb hn
  | 9 => exact rowRULpmpmpm_false hb hn
  | 11 => exact rowRULpmpmppmpmmm_false hb hn
  | 12 => exact rowRULpmpmppmpmmpm_false hb hn
  | 14 => exact rowRULpmpmppmpmmpppm_false hb hn
  | 15 => exact rowRULpmpmppmpmmpppp_false hb hn
  | 16 => exact rowRULpmpmppmpmp_false hb hn
  | 17 => exact rowRULpmpmppmpp_false hb hn
  | 18 => exact rowRULpmpmppp_false hb hn
  | 19 => exact rowRULpmpp_false hb hn
  | 20 => exact rowRULpp_false hb hn
  | 21 => exact rowRLU_false hb hn
  | 10 | 13 => cases hPoly
  | _ + 22 => omega

theorem boundsAt_tail (l i : ℕ) (hi : 14 ≤ i) : boundsAt l i = (0,1) := by
  match l with
  | 0 =>
    have he : boundListURL[i]? = none := List.getElem?_eq_none (by exact hi)
    simp [boundsAt,boundsURL,he]
  | 1 =>
    have he : boundListRULmmm[i]? = none := List.getElem?_eq_none (by exact hi)
    simp [boundsAt,boundsRULmmm,he]
  | 2 =>
    have he : boundListRULmmpmm[i]? = none := List.getElem?_eq_none (by exact hi)
    simp [boundsAt,boundsRULmmpmm,he]
  | 3 =>
    have he : boundListRULmmpmp[i]? = none := List.getElem?_eq_none (by exact hi)
    simp [boundsAt,boundsRULmmpmp,he]
  | 4 =>
    have he : boundListRULmmpp[i]? = none := List.getElem?_eq_none (by exact hi)
    simp [boundsAt,boundsRULmmpp,he]
  | 5 =>
    have he : boundListRULmp[i]? = none := List.getElem?_eq_none (by exact hi)
    simp [boundsAt,boundsRULmp,he]
  | 6 =>
    have he : boundListRULpmmm[i]? = none := List.getElem?_eq_none (by exact hi)
    simp [boundsAt,boundsRULpmmm,he]
  | 7 =>
    have he : boundListRULpmmp[i]? = none := List.getElem?_eq_none (by exact hi)
    simp [boundsAt,boundsRULpmmp,he]
  | 8 =>
    have he : boundListRULpmpmm[i]? = none := List.getElem?_eq_none (by exact hi)
    simp [boundsAt,boundsRULpmpmm,he]
  | 9 =>
    have he : boundListRULpmpmpm[i]? = none := List.getElem?_eq_none (by exact hi)
    simp [boundsAt,boundsRULpmpmpm,he]
  | 11 =>
    have he : boundListRULpmpmppmpmmm[i]? = none := List.getElem?_eq_none (by exact hi)
    simp [boundsAt,boundsRULpmpmppmpmmm,he]
  | 12 =>
    have he : boundListRULpmpmppmpmmpm[i]? = none := List.getElem?_eq_none (by exact hi)
    simp [boundsAt,boundsRULpmpmppmpmmpm,he]
  | 14 =>
    have he : boundListRULpmpmppmpmmpppm[i]? = none := List.getElem?_eq_none (by exact hi)
    simp [boundsAt,boundsRULpmpmppmpmmpppm,he]
  | 15 =>
    have he : boundListRULpmpmppmpmmpppp[i]? = none := List.getElem?_eq_none (by exact hi)
    simp [boundsAt,boundsRULpmpmppmpmmpppp,he]
  | 16 =>
    have he : boundListRULpmpmppmpmp[i]? = none := List.getElem?_eq_none (by exact hi)
    simp [boundsAt,boundsRULpmpmppmpmp,he]
  | 17 =>
    have he : boundListRULpmpmppmpp[i]? = none := List.getElem?_eq_none (by exact hi)
    simp [boundsAt,boundsRULpmpmppmpp,he]
  | 18 =>
    have he : boundListRULpmpmppp[i]? = none := List.getElem?_eq_none (by exact hi)
    simp [boundsAt,boundsRULpmpmppp,he]
  | 19 =>
    have he : boundListRULpmpp[i]? = none := List.getElem?_eq_none (by exact hi)
    simp [boundsAt,boundsRULpmpp,he]
  | 20 =>
    have he : boundListRULpp[i]? = none := List.getElem?_eq_none (by exact hi)
    simp [boundsAt,boundsRULpp,he]
  | 21 =>
    have he : boundListRLU[i]? = none := List.getElem?_eq_none (by exact hi)
    simp [boundsAt,boundsRLU,he]
  | 10 | 13 | _ + 22 => rfl

end Heilbronn.Ten.OneCorner.TwoLowerBothSides
