import HTAMapFlow

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {X : Set (W U)} {N : NeatFrontier U X} {S : HandleSiteR2 X N .attach}
  {G : Set (W U)} (T : HAUnadaptedTube S G) (D : HTAAdaptFieldData T)
  (F : HTAFlow (htaNormalizedField T D.b))

def htaDirectionDomain : Set (W U) :=
  (T.tube '' modelOpen S.placement S.k) ∩ {w | (T.inv w).1 ≠ 0}

theorem htaDirectionDomain_open : IsOpen (htaDirectionDomain T) :=
  T.inv_smooth.continuousOn.isOpen_inter_preimage T.isOpen_image
    (isClosed_eq continuous_fst continuous_const).isOpen_compl

theorem hta_field_support_direction : tsupport (htaNormalizedField T D.b) ⊆ htaDirectionDomain T :=
  fun w hw => ⟨hta_field_support_image T D hw,
    hta_positive_x_ne_zero T (((htaNormalizedField_support T D.b).trans D.support) hw)⟩

def htaNormalCutoff (z : Disk (5 - S.k)) : ℝ := Real.smoothTransition (2 - ‖z‖ ^ 2)

def htaAdaptTime (w : W U) : ℝ := htaNormalCutoff (S := S) (T.inv w).2 *
  (N.c - N.ρ (T.tube (‖(T.inv w).1‖⁻¹ • (T.inv w).1, (T.inv w).2)))

theorem hta_direction_norm {x : Disk S.k} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  simp [norm_smul, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem hta_direction_region {w : W U} (hw : w ∈ htaDirectionDomain T) :
    (‖(T.inv w).1‖⁻¹ • (T.inv w).1, (T.inv w).2) ∈ modelRegion S.placement S.k := by
  have hi := T.inv_mem hw.1
  refine ⟨?_, (hta_direction_norm hw.2).le.trans (by norm_num), hi.2.2⟩
  cases hp : S.placement with
  | interior => exact mem_univ _
  | half e => simpa [hp, modelDomain] using hi.1
  | mixed e => exact False.elim (S.placement_ne_mixed e hp)

theorem htaAdaptTime_smooth : ContMDiffOn nativeModel 𝓘(ℝ) ∞ (htaAdaptTime T)
    (htaDirectionDomain T) := by
  have hn : ContMDiffOn nativeModel 𝓘(ℝ, MS S.k) ∞
      (fun w => (‖(T.inv w).1‖⁻¹ • (T.inv w).1, (T.inv w).2)) (htaDirectionDomain T) := by
    intro w hw
    have hd : ContDiffAt ℝ ∞ (fun u : MS S.k => (‖u.1‖⁻¹ • u.1, u.2)) (T.inv w) :=
      (((contDiffAt_fst.norm ℝ hw.2).inv (norm_ne_zero_iff.mpr hw.2)).smul
        contDiffAt_fst).prodMk contDiffAt_snd
    exact hd.contMDiffAt.comp_contMDiffWithinAt w
      ((T.inv_smooth w hw.1).mono inter_subset_left)
  have hr := N.smooth.comp_contMDiffOn (T.smooth.comp hn (fun _ hw => hta_direction_region T hw))
  have hb : ContMDiff 𝓘(ℝ, MS S.k) 𝓘(ℝ) ∞
      (fun u : MS S.k => htaNormalCutoff (S := S) u.2) := by
    apply contMDiff_iff_contDiff.mpr
    exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_snd.norm_sq ℝ))
  have hc : ContMDiffOn nativeModel 𝓘(ℝ) ∞
      (fun w => htaNormalCutoff (S := S) (T.inv w).2) (htaDirectionDomain T) :=
    hb.comp_contMDiffOn (T.inv_smooth.mono inter_subset_left)
  change ContMDiffOn nativeModel 𝓘(ℝ) ∞
    (fun w => htaNormalCutoff (S := S) (T.inv w).2 *
      (N.c - N.ρ (T.tube (‖(T.inv w).1‖⁻¹ • (T.inv w).1, (T.inv w).2)))) (htaDirectionDomain T)
  exact hc.mul (contMDiffOn_const.sub hr)

theorem htaAdaptTime_invariant (w : W U) (t : ℝ) : htaAdaptTime T (F.map w t) = htaAdaptTime T w := by
  by_cases hs : w ∈ tsupport (htaNormalizedField T D.b)
  · have hw := hta_field_support_direction T D hs
    dsimp only [htaAdaptTime]
    rw [hta_flow_normal T D F hw.1 t, hta_flow_direction T D F hw.1 hw.2 t]
  · rw [F.stationary w hs t]

/-- Smooth time shifts extend through the complement of the field support by stationarity. -/
theorem hta_timeShift_smooth (q : W U → ℝ) {O : Set (W U)} (hO : IsOpen O)
    (hs : tsupport (htaNormalizedField T D.b) ⊆ O)
    (hq : ContMDiffOn nativeModel 𝓘(ℝ) ∞ q O) :
    ContMDiff nativeModel nativeModel ∞ (fun w => F.map w (q w)) := by
  intro w
  by_cases hw : w ∈ O
  · exact ((F.smooth.comp_contMDiffOn (hq.prodMk contMDiffOn_id)) w hw).contMDiffAt
      (hO.mem_nhds hw)
  · have hws : w ∉ tsupport (htaNormalizedField T D.b) := fun h => hw (hs h)
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport (htaNormalizedField T D.b)).isOpen_compl.mem_nhds hws] with y hy
    exact F.stationary y hy (q y)

def htaAdaptHomeomorph : W U ≃ₜ W U where
  toFun := fun w => F.map w (htaAdaptTime T w)
  invFun := fun w => F.map w (-htaAdaptTime T w)
  left_inv := fun w => by
    change F.map (F.map w (htaAdaptTime T w)) (-htaAdaptTime T (F.map w (htaAdaptTime T w))) = w
    rw [htaAdaptTime_invariant T D F]
    exact F.cancel w (htaAdaptTime T w)
  right_inv := fun w => by
    change F.map (F.map w (-htaAdaptTime T w)) (htaAdaptTime T (F.map w (-htaAdaptTime T w))) = w
    rw [htaAdaptTime_invariant T D F]
    simpa only [neg_neg] using F.cancel w (-htaAdaptTime T w)
  continuous_toFun := (hta_timeShift_smooth T D F _ (htaDirectionDomain_open T)
    (hta_field_support_direction T D) (htaAdaptTime_smooth T)).continuous
  continuous_invFun := (hta_timeShift_smooth T D F _ (htaDirectionDomain_open T)
    (hta_field_support_direction T D) (htaAdaptTime_smooth T).neg).continuous

theorem htaAdaptHomeomorph_smooth : ContMDiff nativeModel nativeModel ∞ (htaAdaptHomeomorph T D F) :=
  hta_timeShift_smooth T D F _ (htaDirectionDomain_open T)
    (hta_field_support_direction T D) (htaAdaptTime_smooth T)

theorem htaAdaptHomeomorph_inv_smooth :
    ContMDiff nativeModel nativeModel ∞ (htaAdaptHomeomorph T D F).symm :=
  hta_timeShift_smooth T D F _ (htaDirectionDomain_open T)
    (hta_field_support_direction T D) (htaAdaptTime_smooth T).neg

theorem hta_inv_core {x : Disk S.k} (hx : x ∈ coreDom S.placement S.k) :
    T.inv (S.core x) = (x, 0) := by
  have hball : x ∈ closedBall (0 : Disk S.k) 1 := by
    cases hp : S.placement with
    | interior => simpa only [hp, coreDom] using hx
    | half e => simpa only [hp, coreDom] using hx
    | mixed e => exact False.elim (S.placement_ne_mixed e hp)
  have hn : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hball
  rw [← T.core x hx]
  exact T.left_inv _ (hta_modelOpen_subset _ _ (hta_plane_modelOpen (by linarith)))

theorem htaAdaptTime_core {x : Disk S.k} (hx : x ∈ coreDom S.placement S.k) (hne : x ≠ 0) :
    htaAdaptTime T (S.core x) = 0 := by
  have hn := hta_direction_norm (S := S) hne
  have hsphere : ‖x‖⁻¹ • x ∈ sphere (0 : Disk S.k) 1 := by
    simpa [mem_sphere, dist_zero_right] using hn
  have harc : ‖x‖⁻¹ • x ∈ attachArc S.placement S.k := by
    cases hp : S.placement with
    | interior => simpa only [hp, attachArc] using hsphere
    | half e => simpa only [hp, attachArc] using hsphere
    | mixed e => exact False.elim (S.placement_ne_mixed e hp)
  have hcore : ‖x‖⁻¹ • x ∈ coreDom S.placement S.k := by
    cases hp : S.placement with
    | interior => simpa only [hp, coreDom] using sphere_subset_closedBall hsphere
    | half e => simpa only [hp, coreDom] using sphere_subset_closedBall hsphere
    | mixed e => exact False.elim (S.placement_ne_mixed e hp)
  have hlevel := N.frontier_subset (S.attaching ⟨‖x‖⁻¹ • x, harc, rfl⟩)
  dsimp only [htaAdaptTime]
  rw [hta_inv_core T hx]
  dsimp only [Prod.fst, Prod.snd]
  rw [T.core _ hcore, hlevel, sub_self, mul_zero]

theorem htaAdaptHomeomorph_core {x : Disk S.k} (hx : x ∈ coreDom S.placement S.k) :
    htaAdaptHomeomorph T D F (S.core x) = S.core x := by
  change F.map (S.core x) (htaAdaptTime T (S.core x)) = S.core x
  by_cases hn : x = 0
  · have hs : S.core x ∉ tsupport (htaNormalizedField T D.b) := by
      intro hs
      have hp := (hta_field_support_direction T D hs).2
      change (T.inv (S.core x)).1 ≠ 0 at hp
      rw [hta_inv_core T hx] at hp
      exact hp hn
    exact F.stationary _ hs _
  · rw [htaAdaptTime_core T hx hn, F.zero]

end Poincare4D.H1.Handle
