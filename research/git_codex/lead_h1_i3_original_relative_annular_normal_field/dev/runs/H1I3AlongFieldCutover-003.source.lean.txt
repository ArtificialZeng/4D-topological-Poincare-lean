import H1I3InteriorNormalCoordinates

noncomputable section
open Set Filter Function Topology Bundle
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I3RelativeNormal

variable {V H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ V H} [IsManifold I ∞ M]

theorem smooth_along_blend {c : ℝ → M} {v w : ℝ → V} {b : ℝ → ℝ} {O : Set ℝ}
    (hO : IsOpen O) (hv : ContMDiffOn 𝓘(ℝ) I.tangent ∞
      (fun t => (⟨c t,v t⟩ : TangentBundle I M)) O)
    (hw : ContMDiffOn 𝓘(ℝ) I.tangent ∞
      (fun t => (⟨c t,w t⟩ : TangentBundle I M)) O)
    (hb : ContDiff ℝ ∞ b) :
    ContMDiffOn 𝓘(ℝ) I.tangent ∞
      (fun t => (⟨c t,blend (b t) (v t) (w t)⟩ : TangentBundle I M)) O := by
  intro t ht
  apply ContMDiffAt.contMDiffWithinAt
  have hvs := Bundle.contMDiffAt_totalSpace.mp (hv.contMDiffAt (hO.mem_nhds ht))
  have hws := Bundle.contMDiffAt_totalSpace.mp (hw.contMDiffAt (hO.mem_nhds ht))
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨hvs.1,?_⟩
  let e := trivializationAt V (TangentSpace I) (c t)
  have hb' : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ b t := hb.contMDiff.contMDiffAt
  have hb'' : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x => 1-b x) t :=
    (contMDiffAt_const (c := (1:ℝ))).sub hb'
  have hsum := (hb''.smul hvs.2).add (hb'.smul hws.2)
  apply hsum.congr_of_eventuallyEq
  have hbase : ∀ᶠ u in 𝓝 t, c u ∈ e.baseSet :=
    hvs.1.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' _))
  filter_upwards [hbase] with u hu
  have lin := e.linear ℝ hu
  let L : V →ₗ[ℝ] V :=
    ⟨⟨fun x => (e (⟨c u,x⟩ : TangentBundle I M)).2,lin.map_add⟩,lin.map_smul⟩
  change L (blend (b u) (v u) (w u)) = (1-b u) • L (v u) + b u • L (w u)
  rw [blend,map_add,map_smul,map_smul]

def cutover {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b : ℝ) (f g : ℝ → V) (t : ℝ) : V :=
  blend (Real.smoothTransition ((t-a)/(b-a))) (f t) (g t)

theorem cutover_left {a b t : ℝ} (hab : a < b) (ht : t ≤ a) (f g : ℝ → V) :
    cutover a b f g t = f t := by
  rw [cutover,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ht) (sub_nonneg.mpr hab.le))]
  simp [blend]

theorem cutover_right {a b t : ℝ} (hab : a < b) (ht : b ≤ t) (f g : ℝ → V) :
    cutover a b f g t = g t := by
  rw [cutover,Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (sub_pos.mpr hab)]; linarith)]
  simp [blend]

theorem smooth_along_cutover {c : ℝ → M} {f g : ℝ → V}
    {l L R r a b : ℝ} (hlL : l ≤ L) (hRr : R ≤ r) (hLa : L < a) (hab : a < b) (hbR : b < R)
    (hf : ContMDiffOn 𝓘(ℝ) I.tangent ∞
      (fun t => (⟨c t,f t⟩ : TangentBundle I M)) (Ioo l R))
    (hg : ContMDiffOn 𝓘(ℝ) I.tangent ∞
      (fun t => (⟨c t,g t⟩ : TangentBundle I M)) (Ioo L r)) :
    ContMDiffOn 𝓘(ℝ) I.tangent ∞
      (fun t => (⟨c t,cutover a b f g t⟩ : TangentBundle I M)) (Ioo l r) := by
  intro t ht
  rcases lt_or_ge t a with hl | hl
  · have hAt := hf.contMDiffAt (isOpen_Ioo.mem_nhds ⟨ht.1,hl.trans (hab.trans hbR)⟩)
    apply (hAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [Iio_mem_nhds hl] with x hx
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (cutover_left hab (show x < a from hx).le f g))
  rcases lt_or_ge b t with hr | hr
  · have hAt := hg.contMDiffAt (isOpen_Ioo.mem_nhds ⟨hLa.trans (hab.trans hr),ht.2⟩)
    apply (hAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (cutover_right hab (show b < x from hx).le f g))
  have hs := smooth_along_blend (isOpen_Ioo (a := L) (b := R))
    (hf.mono (fun x hx => ⟨?_,hx.2⟩)) (hg.mono (fun x hx => ⟨hx.1,?_⟩))
    (b := fun t => Real.smoothTransition ((t-a)/(b-a)))
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  · exact (hs.contMDiffAt (isOpen_Ioo.mem_nhds ⟨hLa.trans_le hl,hr.trans_lt hbR⟩)).contMDiffWithinAt
  · exact hlL.trans_lt hx.1
  · exact hx.2.trans_le hRr

end Poincare4D.H1.Handle.I3RelativeNormal
