import I3CChartParameters
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Set Filter MeasureTheory
open scoped ContDiff
#check Real.smoothTransition.pos_of_pos
#check Real.smoothTransition.nonneg
#check Real.smoothTransition.le_one
#check Real.smoothTransition.contDiff
#check Complex.normSq_eq_norm_sq
#check Complex.contDiff_normSq
#check Complex.reCLM
#check Complex.imCLM
#check ContDiff.fderiv
#check ContDiff.clm_apply
#check HasFDerivAt.smul
#check HasFDerivAt.mul
#check HasFDerivAt.congr_fderiv
#check Complex.abs_re_le_norm
#check Complex.abs_im_le_norm
#check Continuous.exists_contDiff_approx_and_eqOn
#check Metric.norm_le_of_norm_le
#check Prod.norm_fst_le
#check Prod.norm_snd_le
#check IsLocalMin.fderiv_eq_zero
