from pathlib import Path
base=Path('Poincare4DModern/Core')
p=base/'BKKPR15_16Stage3TwoScaleMove4D.lean'
s=p.read_text()
i=s.index('/-- If `p₀')
j=s.index('private lemma manifoldTransverseSign4D_eq_pm_one',i)
first=s[i:j] # includes public strip lemma + private congr_nhds
st=s.index('  have hba_step2 :')
en=s.index('  choose ε_in_r',st)
part=s[st:en]
goal,proof=part.split(' := by\n    intro r\n',1)
goal=goal[len('  have hba_step2 : '):]
# Replace bound expressions that previously depended definitionally on giant local definitions.
proof=proof.replace('    have hra_le_step : r_a r ≤ δ_s_step / 2 := (hra_le r).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (by dsimp [δ_s_step]; linarith)))','    have hra_le_step : r_a r ≤ δ_s_step / 2 := (hra_le r).trans ((min_le_left _ _).trans hrloc_le_step)')
i1=proof.index('    have hδsb_lt_step :')
j1=proof.index('    have hSbp_eq_f',i1)
proof=proof[:i1]+'''    have hδsb_le_step : δ_s_b r ≤ δ_s_step / 2 :=
      (hδsb_le r).trans ((hrlb_le r).trans hrloc_le_step)
'''+proof[j1:]
proof=proof.replace('hδsb_lt_step.le','hδsb_le_step').replace('hδsb_lt_step','hδsb_le_step')
i1=proof.index('    have hdy_a :')
j1=proof.index('    have hstrip_p',i1)
hdy=proof[i1:j1]
proof=proof[:i1]+proof[j1:]
proof=proof.replace('hdy_a.trans','(hdy_a r).trans').replace('hdy_b.trans','(hdy_b r).trans').replace('((hrlb_le r).trans ((min_le_right _ _).trans (min_le_left _ _)))','((hrlb_le r).trans hrloc_le_dy)')
# use actual local coordinates from chosen geometry, not the total construction
params='''
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {m_dp : ℕ}
    (Ψ_W : Euc4 → M)
    (a_dp b_dp p_b_pos p_b_neg q_a_pos q_a_neg : Fin m_dp → Euc 2)
    (wCore_at_a : Fin m_dp → Euc 2 → M)
    (r_a r_a_y r_loc_b δ_s_b : Fin m_dp → ℝ)
    (r_W2 δ_mv ε_outer δ_s_step d_y_min r_loc0 t_0 s_0 : ℝ)
    (hrW2_pos : 0 < r_W2) (hδmv_pos : 0 < δ_mv) (hεout_pos : 0 < ε_outer)
    (hδstep_pos : 0 < δ_s_step) (hdy_min_pos : 0 < d_y_min)
    (hrloc_le_step : r_loc0 ≤ δ_s_step / 2) (hrloc_le_dy : r_loc0 ≤ d_y_min / 2)
    (hΨW_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_W (Metric.thickening r_W2 parabLens4D))
    (hΨW_bij : ∀ z ∈ Metric.thickening r_W2 parabLens4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ_W z) ∘ Ψ_W) z))
    (ha_int : ∀ r, a_dp r ∈ parabLensInt2D)
    (hb_int : ∀ r, b_dp r ∈ parabLensInt2D)
    (hdy_a : ∀ r, d_y_min ≤ min ((1 - |(a_dp r) 0|) / 4)
      (min ((1 - (a_dp r) 0 ^ 2 - (a_dp r) 1) / 4) (((a_dp r) 1 - ((a_dp r) 0 ^ 2 - 1)) / 4)))
    (hdy_b : ∀ r, d_y_min ≤ min ((1 - |(b_dp r) 0|) / 4)
      (min ((1 - (b_dp r) 0 ^ 2 - (b_dp r) 1) / 4) (((b_dp r) 1 - ((b_dp r) 0 ^ 2 - 1)) / 4)))
    (hwa_eq_near : ∀ r p, ‖p - a_dp r‖ ≤ d_y_min / 4 →
      wCore_at_a r p = Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hra_pos : ∀ r, 0 < r_a r)
    (hra_le : ∀ r, r_a r ≤ min r_loc0 (d_y_min / 4))
    (hba_th : ∀ r, Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]) (r_a r) ⊆ Metric.thickening r_W2 parabLens4D)
    (hray_pos : ∀ r, 0 < r_a_y r)
    (hray_le : ∀ r, r_a_y r ≤ min (r_a r / 2) (d_y_min / 8))
    (hrlb_le : ∀ r, r_loc_b r ≤ r_loc0)
    (hδsb_pos : ∀ r, 0 < δ_s_b r)
    (hδsb_le : ∀ r, δ_s_b r ≤ r_loc_b r)
    (hbb_th : ∀ r, Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r) ⊆ Metric.thickening r_W2 parabLens4D)
    (hp_bp0 : ∀ r, 0 < p_b_pos r 0) (hp_bplt : ∀ r, p_b_pos r 0 < ε_outer)
    (hp_bngt : ∀ r, -ε_outer < p_b_neg r 0) (hp_bn0 : ∀ r, p_b_neg r 0 < 0)
    (hp_bps : ∀ r, |p_b_pos r 1 - (b_dp r) 0| < δ_s_b r)
    (hp_bns : ∀ r, |p_b_neg r 1 - (b_dp r) 0| < δ_s_b r)
    (hp_bp_ball : ∀ r, whitneyMovedCoreVar δ_mv (fun _ => ε_outer) (p_b_pos r) ∈
      Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r))
    (hp_bn_ball : ∀ r, whitneyMovedCoreVar δ_mv (fun _ => ε_outer) (p_b_neg r) ∈
      Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r))
    (hq_ap_ball : ∀ r, q_a_pos r ∈ Metric.ball (a_dp r) (r_a_y r))
    (hq_an_ball : ∀ r, q_a_neg r ∈ Metric.ball (a_dp r) (r_a_y r))
    (hpb_ne : ∀ r, p_b_pos r ≠ p_b_neg r) (hqa_ne : ∀ r, q_a_pos r ≠ q_a_neg r)
    (hEq_bp : ∀ r, Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) (p_b_pos r)) = wCore_at_a r (q_a_pos r))
    (hEq_bn : ∀ r, Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) (p_b_neg r)) = wCore_at_a r (q_a_neg r))
    (hsgn_bp : ∀ r, manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv (fun _ => ε_outer))
      (wCore_at_a r) (p_b_pos r) (q_a_pos r) ≠ 0)
    (hsgn_bn : ∀ r, manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv (fun _ => ε_outer))
      (wCore_at_a r) (p_b_neg r) (q_a_neg r) ≠ 0)
    (hb_uniq : ∀ r, ∀ p : Euc 2, ∀ y ∈ Metric.closedBall (a_dp r) (r_a_y r),
      |p 0| ≤ ε_outer → |p 1 - (b_dp r) 0| ≤ δ_s_b r →
      whitneyMovedCoreVar δ_mv (fun _ => ε_outer) p ∈
        Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r) →
      Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) p) = wCore_at_a r y →
      (p = p_b_pos r ∧ y = q_a_pos r) ∨ (p = p_b_neg r ∧ y = q_a_neg r))
    (hqa_int : ∀ r q, q ∈ Metric.ball (a_dp r) (r_a_y r) → q ∈ parabLensInt2D) :
'''
# the proof still needs wCore definition. replace its abstract hypothesis with local variant
proof='    let wCore : Euc 2 → M := fun p => Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])\n'+proof
# first helper contains private lemma same as main, keep duplicate private if needed; public lemma moved.
head='''import Poincare4DModern.Core.BKKPR15_16Stage3CompactCapture4D

/-! Local two-width intersection pairs on a self-intersecting Whitney disc. -/
noncomputable section
open Metric Set Filter Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff
namespace Poincare4DModern.Core

'''
new=head+first+'set_option maxHeartbeats 4000000 in\n/-- Resolve the two transverse coincidences on a frozen outer strip into four pairs using a second, narrower strip. -/\ntheorem stage3_second_width_pairs'+params+goal+' := by\n    intro r\n'+proof+'\n#print axioms stage3_second_width_pairs\nend Poincare4DModern.Core\n'
(base/'BKKPR15_16Stage3SecondWidth4D.lean').write_text(new)
# leave original private congr_nhds, remove public strip lemma moved to import.
i2=s.index('private lemma manifoldTransverseSign4D_congr_nhds',i)
s=s[:i]+s[i2:]
s=s.replace('import Poincare4DModern.Core.BKKPR15_16Stage3CompactCapture4D','import Poincare4DModern.Core.BKKPR15_16Stage3SecondWidth4D')
st=s.index('  have hba_step2 :')
en=s.index('  choose ε_in_r',st)
# recreate caller's simple bounds from the old pointwise proof; provide them under universal binders.
hdyA=hdy[:hdy.index('    have hdy_b')]
hdyB=hdy[hdy.index('    have hdy_b'):]
def adjust(h):
 lines=h.splitlines()
 # convert local hdy to ∀ r and adjust indentation
 first=lines[0].replace(': d_y_min',': ∀ r : Fin m_dp, d_y_min').replace(' := by',' := fun r => by')
 return '  '+first[4:]+'\n'+'\n'.join('  '+l[4:] for l in lines[1:])+'\n'
s=s[:st]+adjust(hdyA)+adjust(hdyB)+'''  have hba_step2 := stage3_second_width_pairs orient Ψ_W
    a_dp b_dp p_b_pos p_b_neg q_a_pos q_a_neg wCore_at_a r_a r_a_y r_loc_b δ_s_b
    r_W2 δ_mv ε_outer δ_s_step d_y_min r_loc0 t_0 s_0
    hrW2_pos hδmv_pos hεout_pos hδstep_pos hdy_min_pos
    (by exact (min_le_left _ _).trans (by dsimp [δ_s_step]; linarith))
    ((min_le_right _ _).trans (min_le_left _ _))
    hΨW_sm hΨW_bij ha_int hb_int hdy_a hdy_b
    hwa_eq_near hra_pos hra_le hba_th hray_pos hray_le hrlb_le hδsb_pos hδsb_le hbb_th
    hp_bp0 hp_bplt hp_bngt hp_bn0 hp_bps hp_bns hp_bp_ball hp_bn_ball
    hq_ap_ball hq_an_ball hpb_ne hqa_ne hEq_bp hEq_bn hsgn_bp hsgn_bn hb_uniq hqa_int
'''+s[en:]
p.write_text(s)
