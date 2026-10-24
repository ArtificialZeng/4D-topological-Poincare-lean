import ThirdCoreNativeCoordinates

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualThirdCoreTrack
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open GlobalSelfPlumbing (normalRadius portRadius)
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (ICoord JFour)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualIncomingNativeCutNextSpec

def nativeParameterDomain (negative : Bool) : Set (ℝ × ℝ) :=
  {x | 1/8<x.2 ∧ x.2<1/4 ∧ markedTrack negative x∈annulus (TorusNeighborhood.collarWidth/2)}

theorem nativeParameterDomain_open (negative : Bool) : IsOpen (nativeParameterDomain negative) :=
  (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_const).inter
      ((isOpen_annulus _).preimage (markedTrack_smooth negative).continuous))

theorem nativeParameterDomain_crossing (negative : Bool) : (1/8,7/36)∈nativeParameterDomain negative := by
  refine ⟨by norm_num,by norm_num,?_⟩
  rw [markedTrack_crossing]
  constructor <;> norm_num [annulus,TorusNeighborhood.collarWidth]

theorem dir_pos_smul (a : ℝ) (ha : 0<a) (u : Circle) : dir (a • (u:ℂ))=u := by
  apply Circle.ext
  rw [dir_coe (smul_ne_zero ha.ne' (Circle.coe_ne_zero u))]
  have hac : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp [abs_of_pos ha,Complex.real_smul,hac]

theorem markedTrack_positive (t : I) (r : ℝ) (hr : 1/8<r) :
    0<1+(trackRadii (t,r)).1-7/64 ∧ 0<1+(trackRadii (t,r)).2-3/16 := by
  constructor
  · dsimp [trackRadii]; linarith [t.2.2]
  · dsimp [trackRadii]; nlinarith [t.2.1,t.2.2]

/-- Exact original quotient equality, using ADDITIVE radial marking. -/
theorem nativeTrack_original (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (t : I) (r : ℝ)
    (hO : ((t:ℝ),r)∈nativeParameterDomain (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    fVal T (T.children 1 w).1
        (nativeTrack (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2)
          (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) (e2Prod.symm (t,r))) =
      thirdCoreTrack T w t
        (radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) r) := by
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let negative := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
  obtain ⟨hr,hr',hm⟩ := hO
  obtain ⟨q,hq,hreal⟩ := thirdCoreTrack_radial_formula T w t r hr hr'
  simp only [nativeTrack,ContinuousLinearEquiv.apply_symm_apply]
  rw [incoming_marked_chart_apply T hT _ _ hm,hq]
  unfold TorusNeighborhood.innerOpenPoint TorusNeighborhood.collarPoint
  congr 2
  apply (KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change TorusNeighborhood.collarAmbient
      (dir (markedTrack negative (t,r)).1,dir (markedTrack negative (t,r)).2)
      (TorusNeighborhood.innerCentre +
        (‖(markedTrack negative (t,r)).1‖-1,‖(markedTrack negative (t,r)).2‖-1)) =
    KinkyPlumbing.closedRealization negative _ q
  rw [hreal]
  obtain ⟨h1,h2⟩ := markedTrack_positive t r hr
  simp only [markedTrack,dir_pos_smul _ h1,dir_pos_smul _ h2,norm_smul,Circle.norm_coe,mul_one,
    Real.norm_eq_abs,abs_of_pos h1,abs_of_pos h2]
  apply Prod.ext <;> dsimp [TorusNeighborhood.collarAmbient,TorusNeighborhood.innerCentre]
  · congr 1
    norm_num [normalRadius,TorusNeighborhood.collarWidth]
    ring
  · congr 1
    norm_num [ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap,normalRadius,portRadius]
    ring

end Poincare4D.ActualThirdCoreTrack
