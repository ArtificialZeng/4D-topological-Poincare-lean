import FixedClearedSourceControlCore
import FixedClearedBoundaryTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFixedClearedSourceControl

/-- The stronger source-controlled construction retains the ENTIRE earlier
original fixed-cleared conclusion; only its final new field is dropped. -/
theorem original_target_of_source_control (h : fixedClearedSourceControlTarget) :
    ActualFixedCommonClearedBoundary.fixedClearedNativeBoundaryDataTarget := by
  intro X _ _ _ _ r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf hg harc hindex
    α hα cleared hagree hclear
  obtain ⟨Φ,hΦsource,hΦzero,hclosed,hsmooth,hrank,hhalf,hfrontfib,hfrontgerm,c,J,hJ,hIJ,htarg,hshared,hfib,hmove,hclean,hclock,cM,hcMt,R,hR,hRreal,hcleanM,hpm,hpp,Er,hEr,hEs,Fm,Fs,hFm,hFs,Om,Os,hOm,hOs,hKm,hKs,hmzero,hszero,hmmoving,hssheet,hgermL,hgermR,hmld,hsld,b',hb',hbinv,D,hDdisk,hpatchFormula,hDpatch,_hcontrolled⟩ :=
    h X r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf hg harc hindex
      α hα cleared hagree hclear
  exact ⟨Φ,hΦsource,hΦzero,hclosed,hsmooth,hrank,hhalf,hfrontfib,hfrontgerm,c,J,hJ,hIJ,htarg,hshared,hfib,hmove,hclean,hclock,cM,hcMt,R,hR,hRreal,hcleanM,hpm,hpp,Er,hEr,hEs,Fm,Fs,hFm,hFs,Om,Os,hOm,hOs,hKm,hKs,hmzero,hszero,hmmoving,hssheet,hgermL,hgermR,hmld,hsld,b',hb',hbinv,D,hDdisk,hpatchFormula,hDpatch⟩

theorem original_fixed_cleared_target_retained :
    ActualFixedCommonClearedBoundary.fixedClearedNativeBoundaryDataTarget :=
  original_target_of_source_control fixedClearedSourceControlTarget_holds

end Poincare4D.ActualFixedClearedSourceControl
#print axioms Poincare4D.ActualFixedClearedSourceControl.original_fixed_cleared_target_retained
