import H2NChamberLocalR2
import H2JFieldChart

/-! T2 (layer 4): global smooth height `h`, vertical native field `V` matching `bevelVertField`
on both bevel neighborhoods with `dh(V) = -1` near `M.boundary`, complete flow `Φ`, and
`A3ProductGerm` on `yChamber O i` and `qChamber O i` for every `i : ℕ`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Bundle WithLp
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K DifferentialGeometry.Topology
open DifferentialGeometry.Manifold.RegularLevel DifferentialGeometry.Manifold.RegularZero

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem nativeFlow_curve_smooth {V : NativeField U} (F : NativeFlowFamily V) (x : W U) :
    ContMDiff 𝓘(ℝ) nativeModel ∞ (fun t => F.flow (t,x)) := by
  intro t0
  obtain ⟨G,hG,h0,hsm⟩ := F.smooth_near_zero (F.flow (t0,x))
  have h1 : ContMDiffAt 𝓘(ℝ) (𝓘(ℝ,ℝ).prod nativeModel) ∞ (fun t : ℝ => (t - t0,F.flow (t0,x))) t0 :=
    (contMDiffAt_id.sub contMDiffAt_const).prodMk contMDiffAt_const
  have hmem : (t0 - t0,F.flow (t0,x)) ∈ G := by simpa using h0
  refine ((hsm.contMDiffAt (hG.mem_nhds hmem)).comp t0 h1).congr_of_eventuallyEq (.of_forall fun t => ?_)
  change F.flow (t,x) = F.flow (t - t0,F.flow (t0,x))
  rw [← F.add,sub_add_cancel]

private theorem nativeFlow_scalarDeriv {V : NativeField U} (F : NativeFlowFamily V)
    (x : W U) (t : ℝ) {f : W U → ℝ} (hf : ContMDiff nativeModel 𝓘(ℝ) ∞ f) :
    HasDerivAt (fun s => f (F.flow (s,x))) (mvfderiv nativeModel f (F.flow (t,x)) (V (F.flow (t,x)))) t := by
  let L := mfderiv nativeModel 𝓘(ℝ,ℝ) f (F.flow (t,x))
  let v := V (F.flow (t,x))
  have hL : L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v) = ContinuousLinearMap.toSpanSingleton ℝ (L v) := by
    apply ContinuousLinearMap.ext; intro r; change L (((1 : ℝ →L[ℝ] ℝ) r) • v) = r • L v; rw [map_smul]; rfl
  have hd := ((hf (F.flow (t,x))).mdifferentiableAt (by simp)).hasMFDerivAt.comp t (F.integral x t)
  exact hasDerivAt_iff_hasFDerivAt.mpr ((hasMFDerivAt_iff_hasFDerivAt.1 hd).congr_fderiv hL)

theorem nativeFlow_deriv_const {V : NativeField U} (F : NativeFlowFamily V)
    {f : W U → ℝ} (hf : ContMDiff nativeModel 𝓘(ℝ) ∞ f) {c : ℝ}
    {K : Set (W U)} (hD : ∀ y ∈ K, mvfderiv nativeModel f y (V y) = c)
    {x : W U} {a b : ℝ} (h0 : (0 : ℝ) ∈ Icc a b)
    (hStay : ∀ t ∈ Icc a b, F.flow (t,x) ∈ K) :
    ∀ t ∈ Icc a b, f (F.flow (t,x)) = f x + c * t := by
  let u := fun s : ℝ => f (F.flow (s,x)) - c * s
  have hd (s : ℝ) := nativeFlow_scalarDeriv F x s hf
  have hc : Continuous u := (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt).sub (continuous_const.mul continuous_id)
  have he : ∀ s ∈ Icc a b, u s = u a := constant_of_has_deriv_right_zero hc.continuousOn fun s hs => by
    have hh := (hd s).sub ((hasDerivAt_id s).const_mul c)
    rw [hD _ (hStay s ⟨hs.1,hs.2.le⟩),mul_one,sub_self] at hh; exact hh.hasDerivWithinAt
  intro t ht
  have h := (he t ht).trans (he 0 h0).symm
  change f (F.flow (t,x)) - c * t = f (F.flow (0,x)) - c * 0 at h
  rw [F.zero,mul_zero,sub_zero] at h; linarith

theorem nativeFlow_deriv_linear {V : NativeField U} (F : NativeFlowFamily V)
    {f : W U → ℝ} (hf : ContMDiff nativeModel 𝓘(ℝ) ∞ f)
    {K : Set (W U)} (hD : ∀ y ∈ K, mvfderiv nativeModel f y (V y) = f y)
    {x : W U} {a b : ℝ} (h0 : (0 : ℝ) ∈ Icc a b)
    (hStay : ∀ t ∈ Icc a b, F.flow (t,x) ∈ K) :
    ∀ t ∈ Icc a b, f (F.flow (t,x)) = Real.exp t * f x := by
  let u := fun s : ℝ => Real.exp (-s) * f (F.flow (s,x))
  have hd (s : ℝ) := nativeFlow_scalarDeriv F x s hf
  have hc : Continuous u := (Real.continuous_exp.comp continuous_neg).mul
    (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt)
  have he : ∀ s ∈ Icc a b, u s = u a := constant_of_has_deriv_right_zero hc.continuousOn fun s hs => by
    have he' : HasDerivAt (fun r => Real.exp (-r)) (Real.exp (-s) * -1) s :=
      (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
    have hh := he'.mul (hd s)
    rw [hD _ (hStay s ⟨hs.1,hs.2.le⟩)] at hh
    convert hh.hasDerivWithinAt using 1; ring
  intro t ht
  have h := (he t ht).trans (he 0 h0).symm
  change Real.exp (-t) * f (F.flow (t,x)) = Real.exp (-0) * f (F.flow (0,x)) at h
  rw [neg_zero,Real.exp_zero,one_mul,F.zero] at h
  have hmul := congrArg (fun r => Real.exp t * r) h
  rwa [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at hmul

private theorem deriv_nonneg_of_carrier_germ {f : W U → ℝ} {y : W U}
    (hb : y ∉ cylinderBoundary U) (hf : ∀ᶠ w in 𝓝 y, ContMDiffAt nativeModel 𝓘(ℝ) ∞ f w) (hf0 : f y = 0)
    (v : ShellE)
    (hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ f ((extChartAt nativeModel y).symm (extChartAt nativeModel y y + t • v))) :
    0 ≤ mvfderiv nativeModel f y v := by
  let e := extChartAt nativeModel y
  obtain ⟨V,hV,hread⟩ := mark_chart_neighborhood hb hf
  have hF : ContDiffOn ℝ ∞ (f ∘ e.symm) V := contMDiffOn_iff_contDiffOn.mp
    ((show ContMDiffOn nativeModel _ ∞ f {w | ContMDiffAt nativeModel _ ∞ f w} from fun _ hw => hw.contMDiffWithinAt).comp
      ((contMDiffOn_extChartAt_symm y).mono fun z hz => (hread z hz).1) (fun z hz => (hread z hz).2))
  have hdiff : DifferentiableAt ℝ (f ∘ e.symm) (e y) := (hF.contDiffAt (V.isOpen.mem_nhds hV)).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ => e y + t • v) v 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add (e y)
  have hcomp : HasDerivAt (fun t : ℝ => f (e.symm (e y + t • v))) (fderiv ℝ (f ∘ e.symm) (e y) v) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hval0 : f (e.symm (e y + (0:ℝ) • v)) = 0 := by simp [e.left_inv (mem_extChartAt_source y),hf0]
  have htend := hcomp.tendsto_slope_zero_right
  have heq : mvfderiv nativeModel f y v = fderiv ℝ (f ∘ e.symm) (e y) v := by
    rw [mark_chart_derivative y hdiff]; rfl
  rw [heq]
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin,hpos] with t (ht : 0 < t) hp
  change 0 ≤ t⁻¹ * (f (e.symm (e y + (0 + t) • v)) - f (e.symm (e y + (0:ℝ) • v)))
  rw [zero_add,hval0,sub_zero]; exact mul_nonneg (inv_nonneg.2 ht.le) hp

theorem local_unit_field_of_surj {h : W U → ℝ} (hh : ContMDiff nativeModel 𝓘(ℝ) ∞ h)
    {x : W U} (hb : x ∉ cylinderBoundary U) (hr : Surjective (mfderiv nativeModel 𝓘(ℝ) h x)) :
    ∃ V ∈ 𝓝 x, ∃ L : NativeField U,
      ContMDiffOn nativeModel nativeModel.tangent ∞ (fun y => (⟨y,L y⟩ : TangentBundle nativeModel (W U))) V ∧
      ∀ y ∈ V, mvfderiv nativeModel h y (L y) = -1 := by
  let e := extChartAt nativeModel x
  obtain ⟨V,hV,hread⟩ := mark_chart_neighborhood hb Filter.univ_mem
  have hH : ContDiffOn ℝ ∞ (h ∘ e.symm) V := contMDiffOn_iff_contDiffOn.mp
    ((hh.contMDiffOn (s := univ)).comp ((contMDiffOn_extChartAt_symm x).mono fun z hz => (hread z hz).1) fun _ _ => mem_univ _)
  have hrf : Surjective (fderiv ℝ (h ∘ e.symm) (e x)) := by
    rw [mark_chart_derivative x ((hH.contDiffAt (V.isOpen.mem_nhds hV)).differentiableAt (by simp))]; exact hr
  obtain ⟨Φ,hz,hsub,hΦ⟩ := e1a_scalar_coordinates V.isOpen hV hH hrf (ContinuousLinearEquiv.refl ℝ ℝ)
  let ie : PartialHomeomorph (W U) ShellE :=
    { toPartialEquiv := e, continuousOn_toFun := continuousOn_extChartAt x, continuousOn_invFun := continuousOn_extChartAt_symm x }
  let F := Φ.toOpenPartialHomeomorph
  have hs_open : IsOpen (ie.source ∩ ie ⁻¹' Φ.source) :=
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) Φ.open_source
  have ht_eq : Φ.target ∩ Φ.symm ⁻¹' ie.target = Φ.target :=
    inter_eq_left.2 fun z hzt => (hread _ (hsub (Φ.map_target hzt))).1
  let E0 : OpenPartialHomeomorph (W U) ShellE :=
    { toPartialEquiv := ie.toPartialEquiv.trans F.toPartialEquiv
      open_source := hs_open
      open_target := by change IsOpen (Φ.target ∩ Φ.symm ⁻¹' ie.target); rw [ht_eq]; exact Φ.open_target
      continuousOn_toFun := F.continuousOn.comp (ie.continuousOn.mono inter_subset_left) (fun _ h => h.2)
      continuousOn_invFun := ie.continuousOn_symm.comp (F.continuousOn_symm.mono inter_subset_left) (fun _ h => h.2) }
  have he_sm : ContMDiffOn nativeModel shellEuclidean ∞ e e.source := by
    change ContMDiffOn nativeModel shellEuclidean ∞ (extChartAt nativeModel x) (extChartAt nativeModel x).source
    rw [extChartAt_source]; exact contMDiffOn_extChartAt
  let E : PartialDiffeomorph nativeModel shellEuclidean (W U) ShellE ∞ :=
    { toPartialEquiv := E0.toPartialEquiv
      open_source := E0.open_source
      open_target := E0.open_target
      contMDiffOn_toFun := Φ.contMDiffOn.comp (he_sm.mono inter_subset_left) (fun _ h => h.2)
      contMDiffOn_invFun := (contMDiffOn_extChartAt_symm x).comp (Φ.symm.contMDiffOn.mono inter_subset_left) (fun _ h => h.2) }
  let v : ShellE := (toLp 2 (fun i : Fin 4 => if i = 0 then (-1 : ℝ) else 0),0)
  have hxE : x ∈ E.source := ⟨mem_extChartAt_source x,hz⟩
  refine ⟨E.source,E.open_source.mem_nhds hxE,chartVelocity E v,chartVelocity_smooth E v,fun y hy => ?_⟩
  rw [chartVelocity_read E hh v hy]
  let L0 : ShellE →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).comp (ContinuousLinearMap.fst ℝ Euclidean4 _)
  have heq : h ∘ E.symm =ᶠ[𝓝 (E y)] L0 := by
    filter_upwards [E.open_target.mem_nhds (E.map_source hy)] with z hzt
    have h1 := (hΦ (F.symm z) (F.map_target hzt.1)).1
    change (F (F.symm z)).1 0 = (h ∘ e.symm) (F.symm z) at h1
    rw [F.right_inv hzt.1] at h1; exact h1.symm
  rw [heq.fderiv_eq,L0.fderiv]; simp [L0,v]

/-- Glue a globally smooth nonnegative face depth `ρ` matching `d1`, `d2` identically on the two
inner bevel compacts `K1_in`, `K2_in`, vanishing exactly on `F`, and regular off `M.side`. -/
theorem build_face_depth (O : AnchoredOutput seed) (i : ℕ) (M : RelTriad U)
    (hfree : M.carrier ⊆ freeBand O i)
    (F : Set (W U)) (hF_sub : F ⊆ M.carrier) (hF_comp : IsCompact F)
    (hloc : ∀ x ∈ F \ M.side, Nonempty (LocalRegularFace M.carrier F x))
    {U1 K1_in K1_out : Set (W U)} (hU1 : IsOpen U1) (hK1i : IsCompact K1_in) (hK1o : IsCompact K1_out)
    (h1io : K1_in ⊆ interior K1_out) (h1oU : K1_out ⊆ U1)
    {d1 : W U → ℝ} (hd1_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ d1)
    (hd1_nn : ∀ y ∈ U1, y ∈ M.carrier → 0 ≤ d1 y)
    (hd1_zero : ∀ y ∈ U1, y ∈ F ↔ y ∈ M.carrier ∧ d1 y = 0)
    (hd1_reg : ∀ y ∈ U1 ∩ (F \ M.side), (∀ᶠ w in 𝓝 y, w ∈ M.carrier ↔ 0 ≤ d1 w) ∧ Surjective (mfderiv nativeModel 𝓘(ℝ) d1 y))
    {U2 K2_in K2_out : Set (W U)} (hU2 : IsOpen U2) (hK2i : IsCompact K2_in) (hK2o : IsCompact K2_out)
    (h2io : K2_in ⊆ interior K2_out) (h2oU : K2_out ⊆ U2) (hdis12 : Disjoint U1 U2)
    {d2 : W U → ℝ} (hd2_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ d2)
    (hd2_nn : ∀ y ∈ U2, y ∈ M.carrier → 0 ≤ d2 y)
    (hd2_zero : ∀ y ∈ U2, y ∈ F ↔ y ∈ M.carrier ∧ d2 y = 0)
    (hd2_reg : ∀ y ∈ U2 ∩ (F \ M.side), (∀ᶠ w in 𝓝 y, w ∈ M.carrier ↔ 0 ≤ d2 w) ∧ Surjective (mfderiv nativeModel 𝓘(ℝ) d2 y))
    (hside_cov : M.side ⊆ interior K1_in ∪ interior K2_in) :
    ∃ ρ : W U → ℝ, ContMDiff nativeModel 𝓘(ℝ) ∞ ρ ∧
      (∀ x ∈ K1_in, ρ x = d1 x) ∧ (∀ x ∈ K2_in, ρ x = d2 x) ∧
      (∀ x ∈ M.carrier, 0 ≤ ρ x) ∧ (∀ x ∈ M.carrier, ρ x = 0 ↔ x ∈ F) ∧
      (∀ x ∈ F \ M.side, (∀ᶠ y in 𝓝 x, y ∈ M.carrier ↔ 0 ≤ ρ y) ∧ Surjective (mfderiv nativeModel 𝓘(ℝ) ρ x)) := by
  classical
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) := nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) := ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  obtain ⟨D1,hD1,h1D,hD1U⟩ := exists_compact_between hK1o hU1 h1oU
  obtain ⟨D2,hD2,h2D,hD2U⟩ := exists_compact_between hK2o hU2 h2oU
  obtain ⟨ψ1,hψ1_sm,hψ1_rng,hψ1_one,hψ1_zero⟩ := smooth_cutoff_on_W seed hK1o.isClosed isOpen_interior.isClosed_compl
    (disjoint_compl_right_iff_subset.2 h1D)
  obtain ⟨ψ2,hψ2_sm,hψ2_rng,hψ2_one,hψ2_zero⟩ := smooth_cutoff_on_W seed hK2o.isClosed isOpen_interior.isClosed_compl
    (disjoint_compl_right_iff_subset.2 h2D)
  let F_rest := F \ (interior K1_out ∪ interior K2_out)
  have hF_rest : IsCompact F_rest := hF_comp.diff (isOpen_interior.union isOpen_interior)
  have hrest_ns : ∀ x ∈ F_rest, x ∈ F \ M.side := fun x hx =>
    ⟨hx.1,fun hs => hx.2 ((hside_cov hs).imp (fun h => interior_mono (h1io.trans interior_subset) h)
      (fun h => interior_mono (h2io.trans interior_subset) h))⟩
  have hrest_off : ∀ x ∈ F_rest, x ∉ K1_in ∪ K2_in := fun x hx h =>
    hx.2 (h.imp (fun h1 => h1io h1) (fun h2 => h2io h2))
  let L : ∀ x : F_rest, LocalRegularFace M.carrier F x.val := fun x => Classical.choice (hloc x.val (hrest_ns x.val x.property))
  have hchart (x : F_rest) : ∃ D C : Set (W U), IsCompact D ∧ IsCompact C ∧
      x.val ∈ interior C ∧ C ⊆ interior D ∧ D ⊆ (L x).openSet ∩ (K1_in ∪ K2_in)ᶜ := by
    let O := (L x).openSet ∩ (K1_in ∪ K2_in)ᶜ
    have hO : IsOpen O := (L x).isOpen.inter (hK1i.isClosed.union hK2i.isClosed).isOpen_compl
    obtain ⟨D,hD,hxD,hDO⟩ := exists_compact_between isCompact_singleton hO (singleton_subset_iff.2 ⟨(L x).mem,hrest_off x.val x.property⟩)
    obtain ⟨C,hC,hxC,hCD⟩ := exists_compact_between isCompact_singleton isOpen_interior hxD
    exact ⟨D,C,hD,hC,hxC rfl,hCD,hDO⟩
  choose D C hDc hCc hxC hCD hDO using hchart
  obtain ⟨s,hs_in,hs⟩ := hF_rest.elim_nhds_subcover (fun x => if h : x ∈ F_rest then interior (C ⟨x,h⟩) else ∅)
    (fun x hx => by rw [dite_eq_left hx]; exact isOpen_interior.mem_nhds (hxC ⟨x,hx⟩))
  let s' : Finset F_rest := s.attach.map ⟨fun (p : s) => (⟨p.1,hs_in p.1 p.2⟩ : F_rest),
    fun a b h => Subtype.ext (congrArg (Subtype.val : F_rest → W U) h)⟩
  have hs'_cov : F_rest ⊆ ⋃ x ∈ s', interior (C x) := by
    intro y hy; obtain ⟨x,hxs,hyx⟩ := mem_iUnion₂.1 (hs hy)
    rw [dite_eq_left (hs_in x hxs)] at hyx
    exact mem_iUnion₂.2 ⟨⟨x,hs_in x hxs⟩,Finset.mem_map.2 ⟨⟨x,hxs⟩,Finset.mem_attach _ _,rfl⟩,hyx⟩
  have hcut (x : F_rest) : ∃ φ : W U → ℝ, ContMDiff nativeModel 𝓘(ℝ) ∞ φ ∧
      (∀ y, φ y ∈ Icc (0:ℝ) 1) ∧ (∀ y ∈ C x, φ y = 1) ∧ (∀ y ∉ interior (D x), φ y = 0) :=
    smooth_cutoff_on_W seed (hCc x).isClosed isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 (hCD x))
  choose φ hφ_sm hφ_rng hφ_one hφ_zero using hcut
  let g (x : F_rest) (y : W U) : ℝ := if y ∈ D x then φ x y * (L x).fn y else 0
  have hg_sm (x : F_rest) : ContMDiff nativeModel 𝓘(ℝ) ∞ (g x) := by
    intro y
    by_cases hy : y ∈ D x
    · have hyO : y ∈ (L x).openSet := ((hDO x) hy).1
      have h1 : ContMDiffAt nativeModel 𝓘(ℝ) ∞ (fun w => φ x w * (L x).fn w) y :=
        (hφ_sm x y).mul ((L x).smooth.contMDiffAt ((L x).isOpen.mem_nhds hyO))
      refine h1.congr_of_eventuallyEq (Filter.mem_of_superset ((L x).isOpen.mem_nhds hyO) fun w _ => ?_)
      show g x w = φ x w * (L x).fn w
      dsimp only [g]; split_ifs with hw
      · rfl
      · rw [hφ_zero x w (fun hi => hw (interior_subset hi)),zero_mul]
    · exact contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq
        (Filter.mem_of_superset ((hDc x).isClosed.isOpen_compl.mem_nhds hy) fun w hw => by
          show g x w = 0; exact if_neg hw)
  have hg_zero_off (x : F_rest) {y : W U} (hy : y ∉ D x) : g x y = 0 := if_neg hy
  let Ucov := interior K1_out ∪ interior K2_out ∪ ⋃ x ∈ s', interior (C x)
  have hUcov_open : IsOpen Ucov := (isOpen_interior.union isOpen_interior).union (isOpen_biUnion fun _ _ => isOpen_interior)
  have hF_Ucov : F ⊆ Ucov := fun y hy => by
    by_cases h12 : y ∈ interior K1_out ∪ interior K2_out
    · exact Or.inl h12
    · exact Or.inr (hs'_cov ⟨hy,h12⟩)
  obtain ⟨NF,hNF,hF_NF,hNF_U⟩ := exists_compact_between hF_comp hUcov_open hF_Ucov
  let Kaway := M.carrier \ Ucov
  have hKaway_closed : IsClosed Kaway := M.compact.isClosed.sdiff hUcov_open
  have hdis_away : Disjoint Kaway (NF ∪ K1_in ∪ K2_in) := disjoint_left.2 fun y hy h => by
    rcases h with (hnf | hk1) | hk2
    · exact hy.2 (hNF_U hnf)
    · exact hy.2 (Or.inl (Or.inl (h1io hk1)))
    · exact hy.2 (Or.inl (Or.inr (h2io hk2)))
  obtain ⟨ψin,hψin_sm,hψin_rng,hψin_one,hψin_zero⟩ := smooth_cutoff_on_W seed hKaway_closed
    ((hNF.isClosed.union hK1i.isClosed).union hK2i.isClosed) hdis_away
  let ρ (y : W U) : ℝ := ψ1 y * d1 y + ψ2 y * d2 y + (∑ x ∈ s', g x y) + ψin y
  have hρ_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ ρ :=
    (((hψ1_sm.mul hd1_sm).add (hψ2_sm.mul hd2_sm)).add (ContMDiff.sum fun x _ => hg_sm x)).add hψin_sm
  have ht1_nn (y : W U) (hy : y ∈ M.carrier) : 0 ≤ ψ1 y * d1 y := by
    by_cases h : y ∈ D1
    · exact mul_nonneg (hψ1_rng y).1 (hd1_nn y (hD1U h) hy)
    · rw [hψ1_zero y (fun hi => h (interior_subset hi)),zero_mul]
  have ht2_nn (y : W U) (hy : y ∈ M.carrier) : 0 ≤ ψ2 y * d2 y := by
    by_cases h : y ∈ D2
    · exact mul_nonneg (hψ2_rng y).1 (hd2_nn y (hD2U h) hy)
    · rw [hψ2_zero y (fun hi => h (interior_subset hi)),zero_mul]
  have hgx_nn (x : F_rest) (y : W U) (hy : y ∈ M.carrier) : 0 ≤ g x y := by
    dsimp only [g]; split_ifs with h
    · exact mul_nonneg (hφ_rng x y).1 (((L x).carrier_iff y ((hDO x h).1)).1 hy)
    · exact le_rfl
  refine ⟨ρ,hρ_sm,?_,?_,?_,?_,?_⟩
  · intro y hy
    have h1 : ψ1 y = 1 := hψ1_one y (interior_subset (h1io hy))
    have h2 : ψ2 y = 0 := hψ2_zero y fun hi => disjoint_left.1 hdis12 (h1oU (interior_subset (h1io hy))) (hD2U (interior_subset hi))
    have h3 : ∀ x ∈ s', g x y = 0 := fun x _ => hg_zero_off x fun hd => (hDO x hd).2 (Or.inl hy)
    have h4 : ψin y = 0 := hψin_zero y (Or.inl (Or.inr hy))
    simp [ρ,h1,h2,h4,Finset.sum_eq_zero h3]
  · intro y hy
    have h1 : ψ1 y = 0 := hψ1_zero y fun hi => disjoint_left.1 hdis12 (hD1U (interior_subset hi)) (h2oU (interior_subset (h2io hy)))
    have h2 : ψ2 y = 1 := hψ2_one y (interior_subset (h2io hy))
    have h3 : ∀ x ∈ s', g x y = 0 := fun x _ => hg_zero_off x fun hd => (hDO x hd).2 (Or.inr hy)
    have h4 : ψin y = 0 := hψin_zero y (Or.inr hy)
    simp [ρ,h1,h2,h4,Finset.sum_eq_zero h3]
  · intro y hy
    exact add_nonneg (add_nonneg (add_nonneg (ht1_nn y hy) (ht2_nn y hy))
      (Finset.sum_nonneg fun x _ => hgx_nn x y hy)) (hψin_rng y).1
  · intro y hy; constructor
    · intro h0
      have hsum_nn : 0 ≤ ∑ x ∈ s', g x y := Finset.sum_nonneg fun x _ => hgx_nn x y hy
      have h1 : ψ1 y * d1 y = 0 := by linarith [ht1_nn y hy,ht2_nn y hy,hsum_nn,(hψin_rng y).1]
      have h2 : ψ2 y * d2 y = 0 := by linarith [ht1_nn y hy,ht2_nn y hy,hsum_nn,(hψin_rng y).1]
      have h3 : ∑ x ∈ s', g x y = 0 := by linarith [ht1_nn y hy,ht2_nn y hy,hsum_nn,(hψin_rng y).1]
      have h4 : ψin y = 0 := by linarith [ht1_nn y hy,ht2_nn y hy,hsum_nn,(hψin_rng y).1]
      by_cases hu : y ∈ Ucov
      · rcases hu with (h1' | h2') | hx'
        · rw [hψ1_one y (interior_subset h1'),one_mul] at h1; exact (hd1_zero y (h1oU (interior_subset h1'))).2 ⟨hy,h1⟩
        · rw [hψ2_one y (interior_subset h2'),one_mul] at h2; exact (hd2_zero y (h2oU (interior_subset h2'))).2 ⟨hy,h2⟩
        · obtain ⟨x,hxs',hyc⟩ := mem_iUnion₂.1 hx'
          have hgx0 : g x y = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hgx_nn z y hy)).1 h3 x hxs'
          have hyd : y ∈ D x := interior_subset (hCD x (interior_subset hyc))
          dsimp only [g] at hgx0; rw [if_pos hyd,hφ_one x y (interior_subset hyc),one_mul] at hgx0
          exact ((L x).face_iff y ((hDO x hyd).1)).2 ⟨hy,hgx0⟩
      · have : ψin y = 1 := hψin_one y ⟨hy,hu⟩; linarith
    · intro hyF
      have h1 : ψ1 y * d1 y = 0 := by
        by_cases h : y ∈ D1
        · rw [((hd1_zero y (hD1U h)).1 hyF).2,mul_zero]
        · rw [hψ1_zero y (fun hi => h (interior_subset hi)),zero_mul]
      have h2 : ψ2 y * d2 y = 0 := by
        by_cases h : y ∈ D2
        · rw [((hd2_zero y (hD2U h)).1 hyF).2,mul_zero]
        · rw [hψ2_zero y (fun hi => h (interior_subset hi)),zero_mul]
      have h3 : ∀ x ∈ s', g x y = 0 := fun x _ => by
        dsimp only [g]; split_ifs with h
        · rw [(((L x).face_iff y ((hDO x h).1)).1 hyF).2,mul_zero]
        · rfl
      have h4 : ψin y = 0 := hψin_zero y (Or.inl (Or.inl (interior_subset (hF_NF hyF))))
      simp [ρ,h1,h2,h4,Finset.sum_eq_zero h3]
  · intro y hy
    have hnb : y ∉ cylinderBoundary U := mark_free_off_physical O i (hfree (hF_sub hy.1))
    -- Local carrier iff + surjectivity at y ∈ F \ M.side
    have hev_in : ∀ᶠ w in 𝓝 y, ψin w = 0 :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds (hF_NF hy.1)) fun w hw => hψin_zero w (Or.inl (Or.inl (interior_subset hw)))
    have hev1 : ∀ᶠ w in 𝓝 y, (w ∈ M.carrier → 0 ≤ ψ1 w * d1 w) ∧ (w ∉ M.carrier → ψ1 w * d1 w ≤ 0) := by
      by_cases h : y ∈ D1
      · filter_upwards [(hd1_reg y ⟨hD1U h,hy⟩).1] with w hw
        exact ⟨fun hc => mul_nonneg (hψ1_rng w).1 (hw.1 hc),fun hnc => mul_nonpos_of_nonneg_of_nonpos (hψ1_rng w).1 (lt_of_not_ge (fun h0 => hnc (hw.2 h0))).le⟩
      · filter_upwards [hD1.isClosed.isOpen_compl.mem_nhds h] with w hw
        have hz : ψ1 w = 0 := hψ1_zero w (fun hi => hw (interior_subset hi))
        simp [hz]
    have hev2 : ∀ᶠ w in 𝓝 y, (w ∈ M.carrier → 0 ≤ ψ2 w * d2 w) ∧ (w ∉ M.carrier → ψ2 w * d2 w ≤ 0) := by
      by_cases h : y ∈ D2
      · filter_upwards [(hd2_reg y ⟨hD2U h,hy⟩).1] with w hw
        exact ⟨fun hc => mul_nonneg (hψ2_rng w).1 (hw.1 hc),fun hnc => mul_nonpos_of_nonneg_of_nonpos (hψ2_rng w).1 (lt_of_not_ge (fun h0 => hnc (hw.2 h0))).le⟩
      · filter_upwards [hD2.isClosed.isOpen_compl.mem_nhds h] with w hw
        have hz : ψ2 w = 0 := hψ2_zero w (fun hi => hw (interior_subset hi))
        simp [hz]
    have hevg (x : F_rest) : ∀ᶠ w in 𝓝 y, (w ∈ M.carrier → 0 ≤ g x w) ∧ (w ∉ M.carrier → g x w ≤ 0) := by
      by_cases h : y ∈ D x
      · filter_upwards [(L x).isOpen.mem_nhds ((hDO x h).1)] with w hw
        dsimp only [g]; split_ifs with hwd
        · exact ⟨fun hc => mul_nonneg (hφ_rng x w).1 (((L x).carrier_iff w hw).1 hc),
            fun hnc => mul_nonpos_of_nonneg_of_nonpos (hφ_rng x w).1 (lt_of_not_ge fun h0 => hnc (((L x).carrier_iff w hw).2 h0)).le⟩
        · exact ⟨fun _ => le_rfl,fun _ => le_rfl⟩
      · filter_upwards [(hDc x).isClosed.isOpen_compl.mem_nhds h] with w hw
        simp [hg_zero_off x hw]
    have hev_sum : ∀ᶠ w in 𝓝 y, (w ∈ M.carrier → 0 ≤ ∑ x ∈ s', g x w) ∧ (w ∉ M.carrier → ∑ x ∈ s', g x w ≤ 0) := by
      filter_upwards [Filter.eventually_all_finset s' |>.2 fun x _ => hevg x] with w hw
      exact ⟨fun hc => Finset.sum_nonneg fun x hx => (hw x hx).1 hc,
        fun hnc => Finset.sum_nonpos fun x hx => (hw x hx).2 hnc⟩
    -- Pick an active chart β at y with weight 1
    have hact : ∃ (f0 : W U → ℝ), (∀ᶠ w in 𝓝 y, ContMDiffAt nativeModel 𝓘(ℝ) ∞ f0 w) ∧ f0 y = 0 ∧
        Surjective (mfderiv nativeModel 𝓘(ℝ) f0 y) ∧ (∀ᶠ w in 𝓝 y, w ∈ M.carrier ↔ 0 ≤ f0 w) ∧
        (∀ᶠ w in 𝓝 y, w ∉ M.carrier → ρ w < 0) ∧ (∀ v : ShellE,
          (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ f0 ((extChartAt nativeModel y).symm (extChartAt nativeModel y y + t • v))) →
          mvfderiv nativeModel f0 y v ≤ mvfderiv nativeModel ρ y v) := by
      have hρ0 : ρ y = 0 := by
        have h1 : ψ1 y * d1 y = 0 := by
          by_cases h : y ∈ D1
          · rw [((hd1_zero y (hD1U h)).1 hy.1).2,mul_zero]
          · rw [hψ1_zero y (fun hi => h (interior_subset hi)),zero_mul]
        have h2 : ψ2 y * d2 y = 0 := by
          by_cases h : y ∈ D2
          · rw [((hd2_zero y (hD2U h)).1 hy.1).2,mul_zero]
          · rw [hψ2_zero y (fun hi => h (interior_subset hi)),zero_mul]
        have h3 : ∀ x ∈ s', g x y = 0 := fun x _ => by
          dsimp only [g]
          split_ifs with h
          · rw [(((L x).face_iff y ((hDO x h).1)).1 hy.1).2,mul_zero]
          · rfl
        simp [ρ,h1,h2,hψin_zero y (Or.inl (Or.inl (interior_subset (hF_NF hy.1)))),Finset.sum_eq_zero h3]
      have hbase_step (f0 : W U → ℝ) (hf0_sm : ∀ᶠ w in 𝓝 y, ContMDiffAt nativeModel 𝓘(ℝ) ∞ f0 w) (hf0_z : f0 y = 0)
          (hf0_surj : Surjective (mfderiv nativeModel 𝓘(ℝ) f0 y)) (hf0_car : ∀ᶠ w in 𝓝 y, w ∈ M.carrier ↔ 0 ≤ f0 w)
          (hneg : ∀ᶠ w in 𝓝 y, w ∉ M.carrier → ρ w < 0)
          (hev_ge : ∀ᶠ w in 𝓝 y, w ∈ M.carrier → 0 ≤ ρ w - f0 w) :
          ∃ f0' : W U → ℝ, (∀ᶠ w in 𝓝 y, ContMDiffAt nativeModel 𝓘(ℝ) ∞ f0' w) ∧ f0' y = 0 ∧
            Surjective (mfderiv nativeModel 𝓘(ℝ) f0' y) ∧ (∀ᶠ w in 𝓝 y, w ∈ M.carrier ↔ 0 ≤ f0' w) ∧
            (∀ᶠ w in 𝓝 y, w ∉ M.carrier → ρ w < 0) ∧ (∀ v : ShellE,
              (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ f0' ((extChartAt nativeModel y).symm (extChartAt nativeModel y y + t • v))) →
              mvfderiv nativeModel f0' y v ≤ mvfderiv nativeModel ρ y v) := by
        refine ⟨f0,hf0_sm,hf0_z,hf0_surj,hf0_car,hneg,fun v hv => ?_⟩
        have hsub' : 0 ≤ mvfderiv nativeModel (fun w => ρ w - f0 w) y v := by
          refine deriv_nonneg_of_carrier_germ hnb (hf0_sm.mono fun w hw => (hρ_sm w).sub hw)
            (by rw [hρ0,hf0_z,sub_self]) v ?_
          let e := extChartAt nativeModel y
          obtain ⟨V,hV,hr⟩ := mark_chart_neighborhood hnb Filter.univ_mem
          have hcont_e : ContinuousAt e.symm (e y) :=
            (continuousOn_extChartAt_symm y).continuousAt (Filter.mem_of_superset (V.isOpen.mem_nhds hV) fun z hz => (hr z hz).1)
          have hcont_line : ContinuousAt (fun t : ℝ => e y + t • v) 0 :=
            (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
          have hcont : ContinuousAt (fun t : ℝ => e.symm (e y + t • v)) 0 :=
            ContinuousAt.comp (g := e.symm) (f := fun t : ℝ => e y + t • v) (x := (0 : ℝ))
              (by simpa using hcont_e) hcont_line
          have htend : Tendsto (fun t : ℝ => e.symm (e y + t • v)) (𝓝 (0:ℝ)) (𝓝 y) := by
            simpa [e.left_inv (mem_extChartAt_source y)] using hcont.tendsto
          have hnhds := (htend.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually (hf0_car.and hev_ge)
          filter_upwards [hv,hnhds] with t ht htn; exact htn.2 (htn.1.2 ht)
        have hd_sub : mvfderiv nativeModel (fun w => ρ w - f0 w) y =
            mvfderiv nativeModel ρ y - mvfderiv nativeModel f0 y :=
          ((hρ_sm y).mdifferentiableAt (by simp)).hasMFDerivAt.sub (hf0_sm.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt |>.mfderiv
        rw [hd_sub] at hsub'
        change 0 ≤ mvfderiv nativeModel ρ y v - mvfderiv nativeModel f0 y v at hsub'; linarith
      rcases hF_Ucov hy.1 with (h1' | h2') | hx'
      · have hyU1 : y ∈ U1 := h1oU (interior_subset h1')
        refine hbase_step d1 (Eventually.of_forall hd1_sm) ((hd1_zero y hyU1).1 hy.1).2 (hd1_reg y ⟨hyU1,hy⟩).2 (hd1_reg y ⟨hyU1,hy⟩).1 ?_ ?_
        · filter_upwards [hev_in,hev2,hev_sum,(hd1_reg y ⟨hyU1,hy⟩).1,isOpen_interior.mem_nhds h1'] with w hwin hw2 hws hwd hw1 hnc
          have h1w : ψ1 w = 1 := hψ1_one w (interior_subset hw1)
          have hdlt : d1 w < 0 := lt_of_not_ge fun h0 => hnc (hwd.2 h0)
          dsimp only [ρ]; rw [h1w,one_mul,hwin]; linarith [hw2.2 hnc,hws.2 hnc]
        · filter_upwards [hev_in,hev2,hev_sum,isOpen_interior.mem_nhds h1'] with w hwin hw2 hws hw1 hc
          have h1w : ψ1 w = 1 := hψ1_one w (interior_subset hw1)
          dsimp only [ρ]; rw [h1w,one_mul,hwin]; linarith [hw2.1 hc,hws.1 hc]
      · have hyU2 : y ∈ U2 := h2oU (interior_subset h2')
        refine hbase_step d2 (Eventually.of_forall hd2_sm) ((hd2_zero y hyU2).1 hy.1).2 (hd2_reg y ⟨hyU2,hy⟩).2 (hd2_reg y ⟨hyU2,hy⟩).1 ?_ ?_
        · filter_upwards [hev_in,hev1,hev_sum,(hd2_reg y ⟨hyU2,hy⟩).1,isOpen_interior.mem_nhds h2'] with w hwin hw1 hws hwd hw2 hnc
          have h2w : ψ2 w = 1 := hψ2_one w (interior_subset hw2)
          have hdlt : d2 w < 0 := lt_of_not_ge fun h0 => hnc (hwd.2 h0)
          dsimp only [ρ]; rw [h2w,one_mul,hwin]; linarith [hw1.2 hnc,hws.2 hnc]
        · filter_upwards [hev_in,hev1,hev_sum,isOpen_interior.mem_nhds h2'] with w hwin hw1 hws hw2 hc
          have h2w : ψ2 w = 1 := hψ2_one w (interior_subset hw2)
          dsimp only [ρ]; rw [h2w,one_mul,hwin]; linarith [hw1.1 hc,hws.1 hc]
      · obtain ⟨x0,hx0s,hyc⟩ := mem_iUnion₂.1 hx'
        have hyD : y ∈ D x0 := interior_subset (hCD x0 (interior_subset hyc))
        have hyO : y ∈ (L x0).openSet := (hDO x0 hyD).1
        have hsum_split (w : W U) : ∑ x ∈ s', g x w = g x0 w + ∑ x ∈ s'.erase x0, g x w :=
          (Finset.add_sum_erase s' (fun x => g x w) hx0s).symm
        have hev_erase : ∀ᶠ w in 𝓝 y, (w ∈ M.carrier → 0 ≤ ∑ x ∈ s'.erase x0, g x w) ∧ (w ∉ M.carrier → ∑ x ∈ s'.erase x0, g x w ≤ 0) := by
          filter_upwards [Filter.eventually_all_finset (s'.erase x0) |>.2 fun x _ => hevg x] with w hw
          exact ⟨fun hc => Finset.sum_nonneg fun x hx => (hw x hx).1 hc,
            fun hnc => Finset.sum_nonpos fun x hx => (hw x hx).2 hnc⟩
        have hfn_car : ∀ᶠ w in 𝓝 y, w ∈ M.carrier ↔ 0 ≤ (L x0).fn w :=
          Filter.mem_of_superset ((L x0).isOpen.mem_nhds hyO) fun w hw => (L x0).carrier_iff w hw
        refine hbase_step (L x0).fn (Filter.mem_of_superset ((L x0).isOpen.mem_nhds hyO) fun w hw => (L x0).smooth.contMDiffAt ((L x0).isOpen.mem_nhds hw))
          (((L x0).face_iff y hyO).1 hy.1).2 ((L x0).surj y hyO) hfn_car ?_ ?_
        · filter_upwards [hev_in,hev1,hev2,hev_erase,hfn_car,isOpen_interior.mem_nhds hyc] with w hwin hw1 hw2 hwe hwd hwc hnc
          have hwd' : w ∈ D x0 := interior_subset (hCD x0 (interior_subset hwc))
          have hgx0 : g x0 w = (L x0).fn w := by dsimp only [g]; rw [if_pos hwd',hφ_one x0 w (interior_subset hwc),one_mul]
          have hdlt : (L x0).fn w < 0 := lt_of_not_ge fun h0 => hnc (hwd.2 h0)
          dsimp only [ρ]; rw [hsum_split w,hgx0,hwin]; linarith [hw1.2 hnc,hw2.2 hnc,hwe.2 hnc]
        · filter_upwards [hev_in,hev1,hev2,hev_erase,isOpen_interior.mem_nhds hyc] with w hwin hw1 hw2 hwe hwc hc
          have hwd' : w ∈ D x0 := interior_subset (hCD x0 (interior_subset hwc))
          have hgx0 : g x0 w = (L x0).fn w := by dsimp only [g]; rw [if_pos hwd',hφ_one x0 w (interior_subset hwc),one_mul]
          dsimp only [ρ]; rw [hsum_split w,hgx0,hwin]; linarith [hw1.1 hc,hw2.1 hc,hwe.1 hc]
    obtain ⟨f0,hf0_sm,hf0_z,hf0_surj,hf0_car,hneg,hge⟩ := hact
    refine ⟨?_,?_⟩
    · filter_upwards [hev_in,hev1,hev2,hev_sum,hneg] with w hwin hw1 hw2 hws hnegw
      constructor
      · intro hc; dsimp only [ρ]; rw [hwin]; linarith [hw1.1 hc,hw2.1 hc,hws.1 hc]
      · intro hnn; by_contra hnc; linarith [hnegw hnc]
    · obtain ⟨v0,hv⟩ := hf0_surj (1 : ℝ)
      let v : ShellE := v0
      let e := extChartAt nativeModel y
      obtain ⟨V,hV,hread⟩ := mark_chart_neighborhood hnb hf0_sm
      have hF : ContDiffOn ℝ ∞ (f0 ∘ e.symm) V := contMDiffOn_iff_contDiffOn.mp
        ((show ContMDiffOn nativeModel _ ∞ f0 {w | ContMDiffAt nativeModel _ ∞ f0 w} from fun _ hw => hw.contMDiffWithinAt).comp
          ((contMDiffOn_extChartAt_symm y).mono fun z hz => (hread z hz).1) (fun z hz => (hread z hz).2))
      have hdiff : DifferentiableAt ℝ (f0 ∘ e.symm) (e y) := (hF.contDiffAt (V.isOpen.mem_nhds hV)).differentiableAt (by simp)
      have hline : HasDerivAt (fun t : ℝ => e y + t • v) v 0 := by
        simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add (e y)
      have hval1 : fderiv ℝ (f0 ∘ e.symm) (e y) v = 1 := by
        rw [mark_chart_derivative y hdiff]; exact hv
      have hcomp : HasDerivAt (fun t : ℝ => f0 (e.symm (e y + t • v))) 1 0 :=
        hval1 ▸ hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
      have hv_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ f0 (e.symm (e y + t • v)) := by
        have htend := hcomp.tendsto_slope_zero_right
        have hpos := htend.eventually (lt_mem_nhds zero_lt_one)
        have hz0 : f0 (e.symm (e y + (0:ℝ) • v)) = 0 := by simp [e.left_inv (mem_extChartAt_source y),hf0_z]
        filter_upwards [self_mem_nhdsWithin,hpos] with t (ht : 0 < t) hpt
        simp only [zero_add,smul_eq_mul,hz0,sub_zero] at hpt
        exact (pos_of_mul_pos_right hpt (inv_nonneg.2 ht.le)).le
      have h1le : (1 : ℝ) ≤ mvfderiv nativeModel ρ y v0 := hv ▸ hge v hv_pos
      have hne : mvfderiv nativeModel ρ y v0 ≠ 0 := by linarith
      change Surjective (mvfderiv nativeModel ρ y); intro r
      exact ⟨(r / mvfderiv nativeModel ρ y v0) • v0,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hne]⟩

end Poincare4D.H2N
