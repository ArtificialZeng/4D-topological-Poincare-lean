import HGPaste

/-! Continuous inverse and homotopy transport for the original R2 charts. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

lemma hg_isCompact_modelTrace (p : Placement) (k : ℕ) : IsCompact (modelTrace p k) := by
  have h0 : Continuous (@mu0 k) := by unfold mu0; fun_prop
  have h1 : Continuous (@mu1 k) := by
    unfold mu1 beta
    exact h0.add (continuous_const.mul (Real.smoothTransition.continuous.comp (by fun_prop)))
  exact (hg_isCompact_modelRegion _ _).inter_right
    ((isClosed_le continuous_const h1).inter (isClosed_le h0 continuous_const))

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
  {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}

/-- Compactness supplies the inverse needed for continuous pasting in R2. -/
def hg_traceHomeomorph (M : HandleModel X N S O) (i : Fin j) :
    modelTrace (S i).placement (S i).k ≃ₜ
      (M.chart i '' modelTrace (S i).placement (S i).k) := by
  letI : CompactSpace (modelTrace (S i).placement (S i).k) :=
    isCompact_iff_compactSpace.mp (hg_isCompact_modelTrace _ _)
  let e := Equiv.Set.imageOfInjOn (M.chart i) (modelTrace (S i).placement (S i).k)
    ((M.injOn i).mono inter_subset_left)
  exact Continuous.homeoOfEquivCompactToT2 (f := e)
    (((M.smooth i).continuousOn.mono inter_subset_left).domRestrict.subtype_mk _)

lemma hg_traceHomeomorph_apply (M : HandleModel X N S O) (i : Fin j)
    (w : modelTrace (S i).placement (S i).k) :
    (hg_traceHomeomorph M i w : W U) = M.chart i w := rfl

/-- Any continuous, trace-preserving model homotopy transports continuously. -/
theorem hg_transport_homotopy (M : HandleModel X N S O) (i : Fin j)
    (H : C(unitInterval × modelTrace (S i).placement (S i).k, MS (S i).k))
    (hstay : ∀ t x, H (t, x) ∈ modelTrace (S i).placement (S i).k) :
    ∃ K : C(unitInterval × (M.chart i '' modelTrace (S i).placement (S i).k), W U),
      ∀ t w, K (t, hg_traceHomeomorph M i w) = M.chart i (H (t, w)) := by
  let e := hg_traceHomeomorph M i
  let H' : C(unitInterval × modelTrace (S i).placement (S i).k,
      modelTrace (S i).placement (S i).k) :=
    ⟨fun x => ⟨H x, hstay x.1 x.2⟩, H.continuous.subtype_mk _⟩
  let K : C(unitInterval × (M.chart i '' modelTrace (S i).placement (S i).k), W U) :=
    ⟨fun x => (e (H' (x.1, e.symm x.2)) : W U),
      continuous_subtype_val.comp (e.continuous.comp (H'.continuous.comp
        (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))))⟩
  refine ⟨K, ?_⟩
  intro t w
  change (e (H' (t, e.symm (e w))) : W U) = _
  rw [e.symm_apply_apply]
  rfl

/-- Both supplied model retractions fix the chart seam, also after transport. -/
theorem hg_transport_fixes_edge (M : HandleModel X N S O) (i : Fin j)
    {A : Set (MS (S i).k)}
    (H : C(unitInterval × modelTrace (S i).placement (S i).k, MS (S i).k))
    (hfix : ∀ t (x : modelTrace (S i).placement (S i).k),
      (x : MS (S i).k) ∈ A → H (t, x) = x)
    (hedge : ∀ w ∈ modelTrace (S i).placement (S i).k,
      w ∉ modelOpen (S i).placement (S i).k → w ∈ A)
    (K : C(unitInterval × (M.chart i '' modelTrace (S i).placement (S i).k), W U))
    (hK : ∀ t w, K (t, hg_traceHomeomorph M i w) = M.chart i (H (t, w)))
    (t : unitInterval) (w : modelTrace (S i).placement (S i).k)
    (he : (w : MS (S i).k) ∉ modelOpen (S i).placement (S i).k) :
    K (t, hg_traceHomeomorph M i w) = M.chart i w := by
  rw [hK, hfix t w (hedge w w.property he)]

/-- HA2a supplies two continuous transported homotopies, fixed on the thin edge. -/
theorem hg_two_transported_homotopies (hm : modelRetractTarget)
    (M : HandleModel X N S O) (i : Fin j) :
    ∃ K₀ K₁ : C(unitInterval × (M.chart i '' modelTrace (S i).placement (S i).k), W U),
      ∀ t (w : modelTrace (S i).placement (S i).k),
        (w : MS (S i).k) ∉ modelOpen (S i).placement (S i).k →
          K₀ (t, hg_traceHomeomorph M i w) = M.chart i w ∧
          K₁ (t, hg_traceHomeomorph M i w) = M.chart i w := by
  obtain ⟨⟨_, H₀, _, hs₀, _, hf₀, _⟩, ⟨_, H₁, _, hs₁, _, hf₁, _⟩⟩ :=
    hm (S i).placement (S i).k (S i).one_le (S i).le_two
  obtain ⟨K₀, hK₀⟩ := hg_transport_homotopy M i H₀ hs₀
  obtain ⟨K₁, hK₁⟩ := hg_transport_homotopy M i H₁ hs₁
  refine ⟨K₀, K₁, ?_⟩
  intro t w he
  constructor
  · exact hg_transport_fixes_edge M i H₀ hf₀
      (fun w hw he => Or.inl ⟨hw, (hg_thin_edge hw he).1⟩) K₀ hK₀ t w he
  · exact hg_transport_fixes_edge M i H₁ hf₁
      (fun w hw he => Or.inl ⟨hw, (hg_thin_edge hw he).2⟩) K₁ hK₁ t w he

end Poincare4D.H1.Handle
