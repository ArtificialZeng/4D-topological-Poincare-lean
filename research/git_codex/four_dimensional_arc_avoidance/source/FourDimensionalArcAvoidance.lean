import ReferenceBallThinAvoidance
import ActualFourDimensionalEmbeddedArc

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Function
open scoped Manifold ContDiff

namespace Poincare4D.FourDimensionalArcAvoidance

/-- The literal finite family of closed-interval images, not the images of
the full real curves. -/
def obstacles {M : Type*} {m : ℕ} (c : Fin m → ℝ → M) : Set M :=
  ⋃ i : Fin m, c i '' Icc (0 : ℝ) 1

variable {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (I4 : ModelWithCorners ℝ (Fin 4 → ℝ) H)
  [IsManifold I4 ∞ M] [T2Space M] [I4.Boundaryless]
  {m : ℕ} (c : Fin m → ℝ → M)
  (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I4 ∞ (c i))

include I4 hc

omit [IsManifold I4 ∞ M] [T2Space M] [I4.Boundaryless] in
/-- Actual finite smooth interval images are compact and hence closed. -/
theorem isCompact_obstacles : IsCompact (obstacles c) := by
  apply isCompact_iUnion
  intro i
  exact isCompact_Icc.image (hc i).continuous

omit [T2Space M] in
/-- In every sufficiently small actual four-chart, the complement of the
given finite curve images is nonempty and path connected. The one-dimensional
smooth parameter cover is constructed here, not assumed as a certificate. -/
theorem exists_local_pathConnected_complement
    {D : Set M} (hD : IsOpen D) (x : M) (hxD : x ∈ D)
    (N : Set M) (hN : IsOpen N) (hxN : x ∈ N) :
    ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ O ⊆ D ∩ N ∧
      IsPathConnected (O \ obstacles c) := by
  let φ : PartialDiffeomorph I4 𝓘(ℝ, Fin 4 → ℝ) M (Fin 4 → ℝ) ∞ :=
    DifferentialGeometry.PartialDiffeomorph.extChartAt I4 ∞ x
  let ψ := φ.toOpenPartialHomeomorph
  have hxS : x ∈ ψ.source := mem_extChartAt_source x
  have hxT : ψ x ∈ ψ.target ∩ ψ.symm ⁻¹' (D ∩ N) := by
    refine ⟨ψ.map_source hxS, ?_⟩
    rw [mem_preimage, ψ.left_inv hxS]
    exact ⟨hxD, hxN⟩
  have htarget : IsOpen (ψ.target ∩ ψ.symm ⁻¹' (D ∩ N)) :=
    ψ.continuousOn_symm.isOpen_inter_preimage ψ.open_target (hD.inter hN)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (htarget.mem_nhds hxT)
  let Z : Set (Fin 4 → ℝ) := ψ '' (obstacles c ∩ ψ.source)
  have hZ : ∃ (ι : Type) (_ : Countable ι) (U : ι → Set (Fin 1 → ℝ))
      (g : ι → (Fin 1 → ℝ) → (Fin 4 → ℝ)),
      (∀ i, IsOpen (U i)) ∧ (∀ i, ContDiffOn ℝ 1 (g i) (U i)) ∧
      Z ⊆ ⋃ i, g i '' U i := by
    let f : Fin m → (Fin 1 → ℝ) → M := fun i u => c i (u 0)
    let U : Fin m → Set (Fin 1 → ℝ) := fun i => f i ⁻¹' ψ.source
    have hf (i : Fin m) : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) I4 ∞ (f i) :=
      (hc i).comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).contMDiff
    refine ⟨Fin m, inferInstance, U, fun i => ψ ∘ f i, ?_, ?_, ?_⟩
    · intro i
      exact ψ.open_source.preimage (hf i).continuous
    · intro i
      apply contMDiffOn_iff_contDiffOn.mp
      exact (φ.contMDiffOn_toFun.of_le (by exact_mod_cast le_top)).comp
        ((hf i).of_le (by exact_mod_cast le_top)).contMDiffOn (fun u hu => hu)
    · rintro y ⟨z, ⟨hzK, hzS⟩, rfl⟩
      obtain ⟨i, t, ht, hct⟩ : ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, c i t = z := by
        simpa only [obstacles, mem_iUnion, mem_image] using hzK
      refine mem_iUnion.mpr ⟨i, (fun _ : Fin 1 => t), ?_, ?_⟩
      · change c i t ∈ ψ.source
        rw [hct]
        exact hzS
      · change ψ (c i t) = ψ z
        rw [hct]
  have hball :=
    DifferentialGeometry.Topology.IndexOnePartner.isPathConnected_ball_diff_thin
      (by decide : 1 + 2 ≤ 4) hZ (ψ x) hr
  let O : Set M := ψ.symm '' Metric.ball (ψ x) r
  have hOo : IsOpen O :=
    ψ.symm.isOpen_image_of_subset_source Metric.isOpen_ball (fun y hy => (hsub hy).1)
  have hxO : x ∈ O := ⟨ψ x, Metric.mem_ball_self hr, ψ.left_inv hxS⟩
  have hODN : O ⊆ D ∩ N := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hsub hy).2
  have heq : O \ obstacles c = ψ.symm '' (Metric.ball (ψ x) r \ Z) := by
    ext z
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hyK⟩
      refine ⟨y, ⟨hy, ?_⟩, rfl⟩
      rintro ⟨w, ⟨hwK, hwS⟩, hw⟩
      apply hyK
      rw [← hw, ψ.left_inv hwS]
      exact hwK
    · rintro ⟨y, ⟨hy, hyZ⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, ?_⟩
      intro hyK
      apply hyZ
      exact ⟨ψ.symm y, ⟨hyK, ψ.map_target (hsub hy).1⟩, ψ.right_inv (hsub hy).1⟩
  refine ⟨O, hOo, hxO, hODN, ?_⟩
  rw [heq]
  exact hball.image' (ψ.continuousOn_symm.mono (fun y hy => (hsub hy.1).1))

/-- The original path, which may hit the obstacles, still connects its
unobstructed endpoints after removal of the finite smooth curve images.
No connectedness assumption on all of D or on its complement is supplied. -/
theorem joinedIn_complement
    {D : Set M} (hD : IsOpen D) {p q : M}
    (hp : p ∈ D \ obstacles c) (hq : q ∈ D \ obstacles c)
    (hjoin : JoinedIn D p q) : JoinedIn (D \ obstacles c) p q := by
  let J : Set M := {x | ∃ O : Set M, IsOpen O ∧ x ∈ O ∧
    ∀ z ∈ O \ obstacles c, JoinedIn (D \ obstacles c) p z}
  let B : Set M := {x | ∃ O : Set M, IsOpen O ∧ x ∈ O ∧
    ∀ z ∈ O \ obstacles c, ¬JoinedIn (D \ obstacles c) p z}
  have hJo : IsOpen J := isOpen_iff_forall_mem_open.mpr
    (fun x ⟨O, hO, hxO, hpaths⟩ =>
      ⟨O, fun y hy => ⟨O, hO, hy, hpaths⟩, hO, hxO⟩)
  have hBo : IsOpen B := isOpen_iff_forall_mem_open.mpr
    (fun x ⟨O, hO, hxO, hpaths⟩ =>
      ⟨O, fun y hy => ⟨O, hO, hy, hpaths⟩, hO, hxO⟩)
  have hsub : D ⊆ J ∪ B := by
    intro x hx
    obtain ⟨O, hO, hxO, hOD, hpaths⟩ :=
      exists_local_pathConnected_complement I4 c hc hD x hx univ isOpen_univ (mem_univ _)
    obtain ⟨z, hz⟩ := hpaths.nonempty
    have hsubO : O \ obstacles c ⊆ D \ obstacles c := by
      intro y hy
      exact ⟨(hOD hy.1).1, hy.2⟩
    by_cases hj : JoinedIn (D \ obstacles c) p z
    · exact Or.inl ⟨O, hO, hxO, fun w hw =>
        hj.trans ((hpaths.joinedIn z hz w hw).mono hsubO)⟩
    · exact Or.inr ⟨O, hO, hxO, fun w hw hjw =>
        hj (hjw.trans ((hpaths.joinedIn w hw z hz).mono hsubO))⟩
  have hdisj : ∀ x ∈ D, x ∈ J → x ∈ B → False := by
    rintro x hx ⟨O1, hO1, hxO1, h1⟩ ⟨O2, hO2, hxO2, h2⟩
    obtain ⟨O, _, _, hOsub, hpaths⟩ :=
      exists_local_pathConnected_complement I4 c hc hD x hx (O1 ∩ O2)
        (hO1.inter hO2) ⟨hxO1, hxO2⟩
    obtain ⟨z, hzO, hzK⟩ := hpaths.nonempty
    exact h2 z ⟨(hOsub hzO).2.2, hzK⟩ (h1 z ⟨(hOsub hzO).2.1, hzK⟩)
  have hpJ : p ∈ J := by
    obtain ⟨O, hO, hpO, hOD, hpaths⟩ :=
      exists_local_pathConnected_complement I4 c hc hD p hp.1 univ isOpen_univ (mem_univ _)
    refine ⟨O, hO, hpO, fun z hz => ?_⟩
    apply (hpaths.joinedIn p ⟨hpO, hp.2⟩ z hz).mono
    intro y hy
    exact ⟨(hOD hy.1).1, hy.2⟩
  have hqnotB : q ∉ B := by
    intro hqB
    obtain ⟨α, hα⟩ := hjoin
    have hrange : range α ⊆ D := by rintro _ ⟨t, rfl⟩; exact hα t
    obtain ⟨y, hy, hyJ, hyB⟩ := (isPreconnected_range α.continuous) J B hJo hBo
      (hrange.trans hsub) ⟨p, ⟨0, α.source⟩, hpJ⟩ ⟨q, ⟨1, α.target⟩, hqB⟩
    exact hdisj y (hrange hy) hyJ hyB
  rcases hsub hq.1 with ⟨O, _, hqO, hpaths⟩ | hqB
  · exact hpaths q ⟨hqO, hq.2⟩
  · exact False.elim (hqnotB hqB)

/-- Actual finite-curve avoidance followed by the complete regular embedded
arc producer. The forbidden complement connectivity premise is discharged
from the original JoinedIn D inside this theorem. -/
theorem exists_regular_embedded_arc_avoiding
    {D : Set M} (hD : IsOpen D) {p q : M} (hpq : p ≠ q)
    (hp : p ∈ D \ obstacles c) (hq : q ∈ D \ obstacles c)
    (hjoin : JoinedIn D p q) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I4 ∞ γ ∧ γ 0 = p ∧ γ 1 = q ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D \ obstacles c) ∧
      InjOn γ (Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I4 γ t (1 : ℝ) ≠ 0 := by
  exact ActualFourDimensionalEmbeddedArc.exists_regular_embedded_arc I4
    (hD.sdiff (isCompact_obstacles I4 c hc).isClosed) hpq
    (joinedIn_complement I4 c hc hD hp hq hjoin)

end Poincare4D.FourDimensionalArcAvoidance
