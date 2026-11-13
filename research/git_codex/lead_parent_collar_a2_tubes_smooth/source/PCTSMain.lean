import PCTSSmooth

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead

/-- The annular exclusion premise of the original small-data assembly is redundant
once its actual fundamental injectivity premise is supplied. The three remaining
geometric predicates are hypotheses, not producers. -/
theorem pcollA2TargetR2_of_junctionSmall_inj_emb_smooth
    (hJ : junctionSmallTarget)
    (hI : PCA2.FundamentalInjectivityProduced hJ)
    (hE : PCA2.EmbProduced hJ)
    (hS : PCA2.SmoothNegProduced hJ) : pcollA2TargetR2 :=
  pcollA2TargetR2_of_junctionSmall hJ (offTubesAnnulusProduced_of_inj hJ hI) hI hE hS

end Poincare4D.ParentCollarLead
