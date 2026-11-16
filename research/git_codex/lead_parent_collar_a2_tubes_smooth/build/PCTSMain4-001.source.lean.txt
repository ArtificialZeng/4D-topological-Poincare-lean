import PCTSSmoothAll

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead

/-- The actual chosen-map smoothness and annular predicates are now derived.
Only the upstream small-junction, actual injection and actual embedding remain. -/
theorem pcollA2TargetR2_of_junctionSmall_inj_emb
    (hJ : junctionSmallTarget)
    (hI : PCA2.FundamentalInjectivityProduced hJ)
    (hE : PCA2.EmbProduced hJ) : pcollA2TargetR2 :=
  pcollA2TargetR2_of_junctionSmall_inj_emb_smooth hJ hI hE (smoothNegProduced_of_inj hJ hI)

end Poincare4D.ParentCollarLead
