import B2CZeroOneOrbitR3b
import B2SNativeBirthAtRegularPoint

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter TopologicalSpace Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z}

private abbrev Plane := Fin 4 → ℝ

private def transverse : Plane →L[ℝ] E5 :=
  ContinuousLinearMap.pi (Fin.cases 0 fun i => ContinuousLinearMap.proj i)

private theorem transverse_apply (z : Plane) : transverse z = Fin.cons 0 z := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rfl

private def squeeze (ρ : ℝ) (z : Plane) : Plane :=
  fun i => ρ * (z i / (1+(z i)^2))

private theorem squeeze_smooth (ρ : ℝ) : ContDiff ℝ ∞ (squeeze ρ) := by
  apply contDiff_pi.mpr
  intro i
  have h := contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i (n := (∞ : WithTop ℕ∞))
  exact contDiff_const.mul (h.div (contDiff_const.add (h.pow 2)) (fun _ => by positivity))

private theorem squeeze_bound {ρ : ℝ} (hρ : 0 ≤ ρ) (z : Plane) : ‖squeeze ρ z‖ ≤ ρ := by
  apply (pi_norm_le_iff_of_nonneg hρ).mpr
  intro i
  change |ρ*(z i/(1+(z i)^2))| ≤ ρ
  rw [abs_mul,abs_of_nonneg hρ]
  apply mul_le_of_le_one_right hρ
  rw [abs_div,abs_of_pos (by positivity : 0 < 1+(z i)^2)]
  apply (div_le_one (by positivity)).mpr
  nlinarith [sq_nonneg (|z i|- (1/2 : ℝ)),sq_abs (z i)]

private theorem squeeze_derivative (ρ : ℝ) :
    HasFDerivAt (squeeze ρ) (ρ • ContinuousLinearMap.id ℝ Plane) 0 := by
  apply hasFDerivAt_pi''
  intro i
  let w := (ContinuousLinearMap.proj (R := ℝ) i : Plane →L[ℝ] ℝ)
  have hd : HasDerivAt (fun x : ℝ => ρ * (x/(1+x^2))) ρ 0 := by
    have hi := hasDerivAt_id (0:ℝ)
    have hDen := (hasDerivAt_const (0:ℝ) (1:ℝ)).add (hi.pow 2)
    have h := (hi.div hDen (by norm_num)).const_mul ρ
    convert h using 1 <;> norm_num [id]
  have hAt : HasDerivAt (fun x : ℝ => ρ * (x/(1+x^2))) ρ (w (0:Plane)) := by
    simpa only [map_zero] using hd
  have h := hAt.hasFDerivAt.comp (0:Plane) w.hasFDerivAt
  change HasFDerivAt (fun z : Plane => ρ * (z i / (1+(z i)^2))) _ (0:Plane) at h
  change HasFDerivAt (fun z : Plane => ρ * (z i / (1+(z i)^2)))
    (w ∘L (ρ • ContinuousLinearMap.id ℝ Plane)) 0
  have hLin : w ∘L (ρ • ContinuousLinearMap.id ℝ Plane) =
      ContinuousLinearMap.toSpanSingleton ℝ ρ ∘L w := by
    apply ContinuousLinearMap.ext
    intro z
    change ρ * z i = z i * ρ
    exact mul_comm _ _
  rw [hLin]
  exact h

/-- The full native middle-level plane inside any open neighborhood
of a regular point, with its derivative exactly the level kernel. -/
theorem exists_native_level_section4R3b (S : MorseState D) {x : W U}
    (hx : nativeModel.IsInteriorPoint x) (hReg : ¬ IsCriticalPointAt nativeModel S.f x)
    {O : Set (W U)} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ v : Plane → W U, ContMDiff 𝓘(ℝ,Plane) nativeModel ∞ v ∧ v 0 = x ∧
      (∀ z, v z ∈ O ∧ S.f (v z) = S.f x) ∧
      Injective (mfderiv 𝓘(ℝ,Plane) nativeModel v 0) ∧
      LinearMap.range (mfderiv 𝓘(ℝ,Plane) nativeModel v 0).toLinearMap =
        LinearMap.ker (mfderiv nativeModel 𝓘(ℝ,ℝ) S.f x).toLinearMap := by
  obtain ⟨e,he,he0,hHeight⟩ := exists_native_regular_height_chart S x hx hReg
  have hRegO : e.source ∩ e ⁻¹' O ∈ 𝓝 (0:E5) := by
    have hc := e.contMDiffOn.continuousOn.continuousAt (e.open_source.mem_nhds he)
    have h₀ := e.open_source.mem_nhds he
    have h₁ := hc.preimage_mem_nhds (hO.mem_nhds (he0.symm ▸ hxO))
    exact inter_mem h₀ h₁
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hRegO
  let ρ := r/2
  have hρ : 0 < ρ := half_pos hr
  let w := transverse ∘ squeeze ρ
  have hw0 : w 0 = 0 := by
    have he : squeeze ρ (0 : Plane) = 0 := by funext i; simp [squeeze]
    change transverse (squeeze ρ 0) = 0
    rw [he,map_zero]
  have hw (z : Plane) : w z ∈ e.source ∩ e ⁻¹' O := by
    apply hBall
    rw [mem_ball,dist_zero_right]
    apply lt_of_le_of_lt _ (half_lt_self hr)
    apply (pi_norm_le_iff_of_nonneg hρ.le).mpr
    intro i
    change ‖transverse (squeeze ρ z) i‖ ≤ ρ
    rw [transverse_apply]
    cases i using Fin.cases with
    | zero => simpa using hρ.le
    | succ i => exact (norm_le_pi_norm (squeeze ρ z) i).trans (squeeze_bound hρ.le z)
  let v := e ∘ w
  have hwDiff : ContDiff ℝ ∞ w := transverse.contDiff.comp (squeeze_smooth ρ)
  have hv : ContMDiff 𝓘(ℝ,Plane) nativeModel ∞ v :=
    contMDiffOn_univ.mp (e.contMDiffOn.comp hwDiff.contMDiff.contMDiffOn (fun z _ => (hw z).1))
  have hv0 : v 0 = x := by change e (w 0) = x; rw [hw0,he0]
  let J := mfderiv 𝓘(ℝ,E5) nativeModel e (0 : E5)
  let L := mfderiv nativeModel 𝓘(ℝ,ℝ) S.f x
  let heDI := e.isLocalDiffeomorphAt _ _ _ he
  let hJ := heDI.mfderivToContinuousLinearEquiv (by simp)
  have hJe : hJ.toContinuousLinearMap = J := heDI.mfderivToContinuousLinearEquiv_coe (by simp)
  have hJin : Injective J := by rw [← hJe]; exact hJ.injective
  have hJsur : Surjective J := by rw [← hJe]; exact hJ.surjective
  have hcomp : ∀ y : E5, L (J y) = y 0 := by
    have hg : S.f ∘ e =ᶠ[𝓝 (0:E5)] (fun y => S.f x + y 0) :=
      eventuallyEq_of_mem (e.open_source.mem_nhds he) (fun y hy => hHeight y hy)
    have hh := mfderiv_comp (0:E5) (S.smooth.mdifferentiableAt (by simp))
      (e.mdifferentiableAt (by simp) he)
    intro y
    have hd := DFunLike.congr_fun hh y
    rw [mfderiv_eq_fderiv,hg.fderiv_eq,fderiv_const_add] at hd
    change (fderiv ℝ (fun y : E5 => y 0) (0:E5)) y =
      (mfderiv nativeModel 𝓘(ℝ,ℝ) S.f (e 0)) (J y) at hd
    have hProj : HasFDerivAt (fun y : E5 => y 0)
        (ContinuousLinearMap.proj (R := ℝ) (0:Fin 5)) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (0:Fin 5) : E5 →L[ℝ] ℝ).hasFDerivAt
    rw [hProj.fderiv,he0] at hd
    exact hd.symm
  have hDV : ∀ z : Plane, mfderiv 𝓘(ℝ,Plane) nativeModel v 0 z = J (transverse (ρ • z)) := by
    have heAt : MDifferentiableAt 𝓘(ℝ,E5) nativeModel e (w 0) := by
      rw [hw0]
      exact e.mdifferentiableAt (by simp) he
    have hh := mfderiv_comp (0:Plane) heAt (hwDiff.contMDiff.mdifferentiableAt (by simp))
    have hW := transverse.hasFDerivAt.comp 0 (squeeze_derivative ρ)
    intro z
    have hz := DFunLike.congr_fun hh z
    rw [hw0,mfderiv_eq_fderiv,hW.fderiv] at hz
    exact hz
  refine ⟨v,hv,hv0,fun z => ⟨(hw z).2,?_⟩,?_,?_⟩
  · change S.f (e (w z)) = S.f x
    rw [hHeight _ (hw z).1]
    change S.f x + transverse (squeeze ρ z) 0 = _
    rw [transverse_apply,Fin.cons_zero,add_zero]
  · intro z z' h
    have hh := hJin (by simpa only [hDV] using h)
    change (z : Plane) = (z' : Plane)
    funext i
    have heq := congrFun hh i.succ
    rw [transverse_apply,transverse_apply,Fin.cons_succ,Fin.cons_succ] at heq
    exact mul_left_cancel₀ hρ.ne' heq
  · ext v'
    constructor
    · rintro ⟨z,rfl⟩
      apply LinearMap.mem_ker.mpr
      change L (mfderiv 𝓘(ℝ,Plane) nativeModel v 0 z) = 0
      rw [hDV,hcomp,transverse_apply,Fin.cons_zero]
    · intro h
      obtain ⟨y,rfl⟩ := hJsur v'
      have hy : y 0 = 0 := (hcomp y).symm.trans (LinearMap.mem_ker.mp h)
      let z : Plane := fun i => ρ⁻¹ * y i.succ
      refine ⟨z,?_⟩
      change mfderiv 𝓘(ℝ,Plane) nativeModel v 0 z = J y
      rw [hDV,transverse_apply]
      congr 1
      funext i
      cases i using Fin.cases with
      | zero => simpa using hy.symm
      | succ i => simp [z, hρ.ne']

end Poincare4D.B2S.StandaloneR3b
