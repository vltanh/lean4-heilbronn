module

public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Rows.Rows1
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Rows.Rows2
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Rows.Rows3
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Rows.Rows4
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Rows.Rows5
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Rows.Rows6
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Rows.Rows7
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Rows.Rows8
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Rows.Rows9
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Rows.Rows10
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Rows.Rows11
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Rows.Rows12
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Rows.Rows13
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Rows.Rows14
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Rows.Rows15
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Rows.Rows16

/-! The checked leaves for the right-pair, top-point count. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.CentralPairSidePairTop

open Cover SignTrace

set_option maxRecDepth 16384 in
theorem leaf_false {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R)
    (i : ℕ) (hi : i < 77) (ht : AllHold (SFact.Holds (TwoLowerSideTop.physicalPoint
      (TwoLowerSideTop.coordinates h c d f Y Z P Q R))) (pathAt i)) : False := by
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
  · exact RRTmmmmmm_false S ht
  · exact RRTmmmmmp_false S ht
  · exact RRTmmp_false S ht
  · exact RRTmmmp_false S ht
  · exact RRTmmmmpmp_false S ht
  · exact RRTmmmmppp_false S ht
  · exact RRTmmmmpmmm_false S ht
  · exact RRTmmmmpmmp_false S ht
  · exact RRTmpp_false S ht
  · exact RRTmpmp_false S ht
  · exact RRTmpmmmp_false S ht
  · exact RRTmpmmmmmp_false S ht
  · exact RRTmmmmppmm_false S ht
  · exact RRTmmmmppmpm_false S ht
  · exact RRTmmmmppmpp_false S ht
  · exact RRTmpmmmmmmp_false S ht
  · exact RRTmpmmmmmmmp_false S ht
  · exact RRTmpmmmmmmmmp_false S ht
  · exact RRTmpmmmmmmmmmm_false S ht
  · exact RRTmpmmmmmmmmmp_false S ht
  · exact RRTmpmmmmpm_false S ht
  · exact RRTmpmmmmppmmmmmmmm_false S ht
  · exact RRTmpmmmmppmmmmmmmp_false S ht
  · exact RRTmpmmmmppmmmmmmp_false S ht
  · exact RRTmpmmmmppmmmmmp_false S ht
  · exact RRTmpmmmmppmmmmp_false S ht
  · exact RRTmpmmmmppmmmp_false S ht
  · exact RRTmpmmmmppmmp_false S ht
  · exact RRTmpmmmmppmp_false S ht
  · exact RRTmpmmmmpppmmm_false S ht
  · exact RRTmpmmmmpppmmp_false S ht
  · exact RRTmpmmmmpppmp_false S ht
  · exact RRTmpmmmmpppp_false S ht
  · exact RRTmpmmpmmmmm_false S ht
  · exact RRTmpmmpmmmmpmmmm_false S ht
  · exact RRTmpmmpmmmmpmmmpm_false S ht
  · exact RRTmpmmpmmmmpmmmppm_false S ht
  · exact RRTmpmmpmmmmpmmmpppm_false S ht
  · exact RRTmpmmpmmmmpmmmpppp_false S ht
  · exact RRTmpmmpmmmmpmmp_false S ht
  · exact RRTmpmmpmmmmpmp_false S ht
  · exact RRTmpmmpmmmmpp_false S ht
  · exact RRTmpmmpmmmp_false S ht
  · exact RRTmpmmpmmpm_false S ht
  · exact RRTmpmmpmmppm_false S ht
  · exact RRTmpmmpmmpppmmmmmm_false S ht
  · exact RRTmpmmpmmpppmmmmmpm_false S ht
  · exact RRTmpmmpmmpppmmmmmppmmm_false S ht
  · exact RRTmpmmpmmpppmmmmmppmmpm_false S ht
  · exact RRTmpmmpmmpppmmmmmppmmpp_false S ht
  · exact RRTmpmmpmmpppmmmmmppmp_false S ht
  · exact RRTmpmmpmmpppmmmmmppp_false S ht
  · exact RRTmpmmpmmpppmmmmp_false S ht
  · exact RRTmpmmpmmpppmmmp_false S ht
  · exact RRTmpmmpmmpppmmp_false S ht
  · exact RRTmpmmpmmpppmp_false S ht
  · exact RRTmpmmpmmpppp_false S ht
  · exact RRTmpmmpmp_false S ht
  · exact RRTmpmmppmmmm_false S ht
  · exact RRTmpmmppmmmp_false S ht
  · exact RRTmpmmppmmp_false S ht
  · exact RRTmpmmppmpm_false S ht
  · exact RRTmpmmppmppmm_false S ht
  · exact RRTmpmmppmppmp_false S ht
  · exact RRTmpmmppmppp_false S ht
  · exact RRTmpmmppp_false S ht
  · exact RRTpmm_false S ht
  · exact RRTpmpmmm_false S ht
  · exact RRTpmpmmpmmmm_false S ht
  · exact RRTpmpmmpmmmp_false S ht
  · exact RRTpmpmmpmmp_false S ht
  · exact RRTpmpmmpmpm_false S ht
  · exact RRTpmpmmpmpp_false S ht
  · exact RRTpmpmmpp_false S ht
  · exact RRTpmpmp_false S ht
  · exact RRTpmpp_false S ht
  · exact RRTpp_false S ht
  · omega

end Heilbronn.Ten.OneCorner.CentralPairSidePairTop
