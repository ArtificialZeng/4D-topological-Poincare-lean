import H3CornerChartRaw
import H3CornerLocalInverse

noncomputable section
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.H3.OriginalCorner

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 4) S]

theorem branchSum_derivative {d a : ℂ → Four} {D A : ℂ →L[ℝ] Four}
    (hd : HasFDerivAt d D 0) (ha : HasFDerivAt a A 0) (q : Four) :
    HasFDerivAt (branchSum d a q) (D.coprod A) 0 := by
  have hdf : HasFDerivAt d D ((0 : Four).1) := hd
  have haf : HasFDerivAt a A ((0 : Four).2) := ha
  have h := ((hdf.comp (0 : Four) (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Four)))).add
    (haf.comp (0 : Four) (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : Four))))).sub_const q
  convert h using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro z
    rfl

/-- Transfer the geometric inputs through two genuine 2D changes of parameter. -/
def SheetGerms.pullback {d a : ℂ → S} {x y : ℂ} {q : S} (G : SheetGerms d a x y q)
    (D A : ℂ → ℂ) (hD : ContDiff ℝ ∞ D) (hA : ContDiff ℝ ∞ A)
    (hx : D 0 = x) (hy : A 0 = y)
    {LD LA : ℂ ≃L[ℝ] ℂ}
    (hLD : HasFDerivAt D LD.toContinuousLinearMap 0)
    (hLA : HasFDerivAt A LA.toContinuousLinearMap 0) :
    SheetGerms (d ∘ D) (a ∘ A) 0 0 q where
  chart := G.chart
  center_mem := G.center_mem
  interior_point := G.interior_point
  descDomain := D ⁻¹' G.descDomain
  ascDomain := A ⁻¹' G.ascDomain
  desc_open := G.desc_open.preimage hD.continuous
  asc_open := G.asc_open.preimage hA.continuous
  desc_mem := hx ▸ G.desc_mem
  asc_mem := hy ▸ G.asc_mem
  desc_smooth := G.desc_smooth.comp hD.contDiffOn (fun _ hz => hz)
  asc_smooth := G.asc_smooth.comp hA.contDiffOn (fun _ hz => hz)
  complementary := by
    have hd := (G.desc_smooth.contDiffAt (G.desc_open.mem_nhds G.desc_mem)).differentiableAt
      (by simp)
    have ha := (G.asc_smooth.contDiffAt (G.asc_open.mem_nhds G.asc_mem)).differentiableAt
      (by simp)
    have hd' := ((hx.symm ▸ hd.hasFDerivAt : HasFDerivAt (G.chart ∘ d)
      (fderiv ℝ (G.chart ∘ d) x) (D 0)).comp 0 hLD).fderiv
    have ha' := ((hy.symm ▸ ha.hasFDerivAt : HasFDerivAt (G.chart ∘ a)
      (fderiv ℝ (G.chart ∘ a) y) (A 0)).comp 0 hLA).fderiv
    change ((fderiv ℝ ((G.chart ∘ d) ∘ D) 0).coprod
      (fderiv ℝ ((G.chart ∘ a) ∘ A) 0)).IsInvertible
    rw [hd', ha']
    obtain ⟨L, hL⟩ := G.complementary
    refine ⟨(LD.prodCongr LA).trans L, ?_⟩
    apply ContinuousLinearMap.ext
    intro w
    change L (LD w.1, LA w.2) = _
    rw [show L (LD w.1, LA w.2) =
      (L.toContinuousLinearMap) (LD w.1, LA w.2) from rfl, hL]
    rfl

private theorem outwardPlane_inj : Injective outwardPlane := by
  intro x y h
  exact Prod.ext (Complex.ofReal_injective (congrArg Prod.fst h))
    (Complex.ofReal_injective (congrArg Prod.snd h))

private theorem outwardPlane_smooth : ContDiff ℝ ∞ outwardPlane :=
  (Complex.ofRealCLM.contDiff.comp contDiff_fst).prodMk
    (Complex.ofRealCLM.contDiff.comp contDiff_snd)

private theorem unused_kernel (z : Four) :
    unused z = 0 ↔ ∃ s t : ℝ, z = outwardPlane (s, t) := by
  constructor
  · intro h
    have h1 : z.1.im = 0 := congrArg Prod.fst h
    have h2 : z.2.im = 0 := congrArg Prod.snd h
    exact ⟨z.1.re, z.2.re, Prod.ext (Complex.ext (by simp [outwardPlane]) (by simpa [outwardPlane]))
      (Complex.ext (by simp [outwardPlane]) (by simpa [outwardPlane]))⟩
  · rintro ⟨s, t, rfl⟩
    ext <;> simp [unused, outwardPlane]

theorem normalCoordinates_kernel (L : Four ≃L[ℝ] Four) (z : Four) :
    normalCoordinates L z = 0 ↔ ∃ s t : ℝ, z = L (outwardPlane (s, t)) := by
  change unused (L.symm z) = 0 ↔ _
  rw [unused_kernel]
  constructor
  · rintro ⟨s, t, h⟩
    exact ⟨s, t, by rw [← h, L.apply_symm_apply]⟩
  · rintro ⟨s, t, rfl⟩
    exact ⟨s, t, L.symm_apply_apply _⟩

theorem normalCoordinates_surjective (L : Four ≃L[ℝ] Four) :
    Surjective (normalCoordinates L) := by
  rintro ⟨s, t⟩
  refine ⟨L (s • Complex.I, t • Complex.I), ?_⟩
  change unused (L.symm (L _)) = _
  rw [L.symm_apply_apply]
  ext <;> simp [unused, Complex.real_smul, Complex.mul_im]

theorem cornerChart_exists {d a : ℂ → S} {q : S} (hdc : Continuous d) (hac : Continuous a)
    (hd0 : d 0 = q) (ha0 : a 0 = q) (G : SheetGerms d a 0 0 q) :
    Nonempty (CornerChart G.chart d a q) := by
  let e := G.chart
  let V : Set Four :=
    {z | z.1 ∈ G.descDomain ∧ z.2 ∈ G.ascDomain ∧ d z.1 ∈ e.source ∧ a z.2 ∈ e.source}
  have hV : IsOpen V := (G.desc_open.preimage continuous_fst).inter
    ((G.asc_open.preimage continuous_snd).inter
      ((e.open_source.preimage (hdc.comp continuous_fst)).inter
      (e.open_source.preimage (hac.comp continuous_snd))))
  have hV0 : (0 : Four) ∈ V :=
    ⟨G.desc_mem, G.asc_mem, hd0.symm ▸ G.center_mem, ha0.symm ▸ G.center_mem⟩
  let Ψ := branchSum (e ∘ d) (e ∘ a) (e q)
  have hΨ0 : Ψ 0 = e q := by simp [Ψ, branchSum, hd0, ha0]
  have hs : ContDiffOn ℝ ∞ Ψ V := by
    exact ((G.desc_smooth.comp contDiffOn_fst (fun _ hz => hz.1)).add
      (G.asc_smooth.comp contDiffOn_snd (fun _ hz => hz.2.1))).sub contDiffOn_const
  obtain ⟨L, hL⟩ := G.complementary
  have hDeriv : HasFDerivAt Ψ L.toContinuousLinearMap 0 := by
    rw [hL]
    exact branchSum_derivative ((G.desc_smooth.contDiffAt (G.desc_open.mem_nhds
      G.desc_mem)).differentiableAt (by simp)).hasFDerivAt
      ((G.asc_smooth.contDiffAt (G.asc_open.mem_nhds
        G.asc_mem)).differentiableAt (by simp)).hasFDerivAt _
  obtain ⟨P, hP0, hPV, hP, hPinv⟩ := smoothLocalInverse Ψ V hV hV0 hs hDeriv
  rw [hΨ0] at hPinv
  let E := P.trans e.symm
  have he0 : P 0 = e q := (hP 0).trans hΨ0
  have hE0 : (0 : Four) ∈ E.source := by
    refine ⟨hP0, ?_⟩
    change P 0 ∈ e.target
    rw [he0]
    exact e.toPartialEquiv.mapsTo G.center_mem
  have hcenter : E 0 = q := by
    change e.symm (P 0) = q
    rw [he0]
    exact e.toPartialEquiv.left_inv G.center_mem
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (E.open_source.mem_nhds hE0)
  have hprod : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r, (z,w) ∈ E.source := by
    intro z hz w hw
    apply hball
    rw [Metric.mem_ball] at hz hw ⊢
    exact max_lt hz hw
  have leftAxis (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : E (z, 0) = d z := by
    have hm := hprod z hz 0 (mem_ball_self hr)
    have hp : (z, (0 : ℂ)) ∈ P.source := hm.1
    change e.symm (P (z, 0)) = _
    rw [hP]
    change e.symm (e (d z) + e (a 0) - e q) = _
    rw [ha0, add_sub_cancel_right]
    exact e.toPartialEquiv.left_inv (hPV hp).2.2.1
  have rightAxis (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : E (0, z) = a z := by
    have hm := hprod 0 (mem_ball_self hr) z hz
    have hp : ((0 : ℂ), z) ∈ P.source := hm.1
    change e.symm (P (0, z)) = _
    rw [hP]
    change e.symm (e (d 0) + e (a z) - e q) = _
    rw [hd0, add_comm, add_sub_cancel_right]
    exact e.toPartialEquiv.left_inv (hPV hp).2.2.2
  have hPlane : MapsTo outwardPlane (quadrant r) E.source := by
    intro z hz
    apply hprod
    · simpa [Metric.mem_ball, outwardPlane, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg hz.1.1] using hz.1.2
    · simpa [Metric.mem_ball, outwardPlane, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg hz.2.1] using hz.2.2
  have hl_D : L (Complex.I, 0) = fderiv ℝ (e ∘ d) 0 Complex.I := by
    change L.toContinuousLinearMap (Complex.I, 0) = _
    rw [hL]
    simp [e]
  have hl_A : L (0, Complex.I) = fderiv ℝ (e ∘ a) 0 Complex.I := by
    change L.toContinuousLinearMap (0, Complex.I) = _
    rw [hL]
    simp [e]
  refine ⟨⟨P, L, hDeriv, hPinv, hP, E, rfl, hcenter, r, hr, hprod, leftAxis, rightAxis,
    E.contMDiffOn.comp outwardPlane_smooth.contMDiff.contMDiffOn hPlane,
    (E.toPartialEquiv.injOn.comp outwardPlane_inj.injOn hPlane), ?_,
    normalCoordinates_kernel L, ?_, ?_⟩⟩
  · exact unused.hasFDerivAt.comp (e q) hPinv
  · rw [← hl_D]
    change unused (L.symm (L _)) = _
    rw [L.symm_apply_apply]
    ext <;> simp [unused]
  · rw [← hl_A]
    change unused (L.symm (L _)) = _
    rw [L.symm_apply_apply]
    ext <;> simp [unused]

end Poincare4D.H3.OriginalCorner
