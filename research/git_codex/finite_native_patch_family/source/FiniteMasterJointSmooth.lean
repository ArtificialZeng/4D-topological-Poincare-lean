import ParametricPatchStep

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.FiniteNativePatchFamily
open ManifoldRelativeImmersion CoreReembedding.WhitneyGeneralPosition
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {n : ℕ} (e : Fin n→PartialDiffeomorph JFour ICoord X Ambient ∞)
  (ρ : Fin n→ℂ→ℝ) (d : ℂ→X)

/-- The actual ordered fold, not an existential replacement family, is jointly
smooth on one open parameter neighborhood times the ENTIRE source. -/
theorem exists_ordered_joint_smooth (hd : ContMDiff IPlane JFour ∞ d)
    (hρ : ∀i,ContDiff ℝ ∞ (ρ i)) (K : Fin n→Set ℂ)
    (hK : ∀i,IsCompact (K i)) (hsupp : ∀i,tsupport (ρ i)⊆K i)
    (hchart : ∀i,MapsTo d (K i) (e i).source) (l : List (Fin n)) :
    ∃V : Set (Parameters n),IsOpen V ∧ (0:Parameters n)∈V ∧
      ContMDiffOn (JointModel n) JFour ∞ (uncurry (orderedFamily e ρ d l)) (V ×ˢ univ) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨univ,isOpen_univ,mem_univ _,?_⟩
    have hsnd : ContMDiff (JointModel n) IPlane ∞ (Prod.snd : Parameters n × ℂ→ℂ) :=
      contDiff_snd.contMDiff
    exact (hd.comp hsnd).contMDiffOn
  | @append_singleton l i ih =>
    obtain ⟨U,hUo,h0U,hf⟩ := ih
    obtain ⟨V,hVo,h0V,_hVU,hg⟩ := exists_smooth_patch_step e ρ d i (K i) (hK i)
      (hsupp i) (hρ i) (hchart i) (orderedFamily e ρ d l) U hUo h0U hf
      (fun x=>congrFun (ordered_zero e ρ d l) x)
    refine ⟨V,hVo,h0V,?_⟩
    apply hg.congr
    intro q _
    exact congrFun (ordered_append_singleton e ρ d l i q.1) q.2

/-- All finitely many future chart and translated target constraints on a
known constructed family are derived by compactness, then intersected. -/
theorem exists_finite_family_control
    (hρ : ∀i,ContDiff ℝ ∞ (ρ i)) (K : Fin n→Set ℂ)
    (hK : ∀i,IsCompact (K i)) (hsupp : ∀i,tsupport (ρ i)⊆K i)
    (hchart : ∀i,MapsTo d (K i) (e i).source)
    (f : Parameters n→ℂ→X) (U : Set (Parameters n)) (hU : IsOpen U) (h0U : (0:Parameters n)∈U)
    (hf : ContMDiffOn (JointModel n) JFour ∞ (uncurry f) (U ×ˢ univ))
    (hzero : ∀x,f 0 x=d x) :
    ∃V : Set (Parameters n),IsOpen V ∧ (0:Parameters n)∈V ∧
      ContMDiffOn (JointModel n) JFour ∞ (uncurry f) (V ×ˢ univ) ∧
      (∀v∈V,∀j,MapsTo (f v) (K j) (e j).source) ∧
      ∀v∈V,∀j x,f v x∈(e j).source → e j (f v x)-ρ j x • v j∈(e j).target := by
  have H := fun i=>exists_patch_step_control e ρ d i (K i) (hK i) (hsupp i) (hρ i)
    (hchart i) f U hU h0U hf hzero
  choose V hVo h0V hVU hsource htarget using H
  let W : Set (Parameters n) := U∩⋂i,V i
  have hWo : IsOpen W := hU.inter (isOpen_iInter_of_finite hVo)
  have h0W : (0:Parameters n)∈W := ⟨h0U,mem_iInter.mpr h0V⟩
  refine ⟨W,hWo,h0W,hf.mono (prod_mono inter_subset_left subset_rfl),?_,?_⟩
  · intro v hv j
    exact hsource j v (mem_iInter.mp hv.2 j)
  · intro v hv j x hx
    exact htarget j v (mem_iInter.mp hv.2 j) x hx

end Poincare4D.FiniteNativePatchFamily
