import ReferenceEmbeddedSlices

set_option autoImplicit false
set_option maxHeartbeats 4000000
open Set Filter Function
namespace DifferentialGeometry.Topology
open scoped Manifold ContDiff _root_.Topology
namespace IndexOnePartner
noncomputable section
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

-- Reference GeneralPosition.lean:132-189; statement and proof unchanged.
theorem exists_smooth_rel_euclid {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E → F} (hg : Continuous g) {U : Set E} (hU : IsOpen U) (hgU : ContDiffOn ℝ ∞ g U)
    {P C N : Set E} (hP : IsClosed P) (hPU : P ⊆ U) (hC : IsCompact C) (hN : IsOpen N)
    (hCN : C ⊆ N) {η : ℝ} (hη : 0 < η) :
    ∃ g' : E → F, Continuous g' ∧
      (∃ W : Set E, IsOpen W ∧ C ⊆ W ∧ ContDiffOn ℝ ∞ g' (U ∪ W)) ∧
      (∀ z ∈ P, g' z = g z) ∧ (∀ z, z ∉ N → g' z = g z) ∧ ∀ z, ‖g' z - g z‖ < η := by
  classical
  obtain ⟨h, hh⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (𝓘(ℝ, E)) (n := (⊤ : ℕ∞))
    (t := fun z => Metric.ball (g z) η) (fun z => convex_ball _ _)
    (fun z => ⟨g z, (hg.continuousAt.eventually (Metric.ball_mem_nhds (g z) hη)).mono
      fun y hy => by simpa [Metric.mem_ball, dist_comm] using hy⟩)
  have hhs : ContDiff ℝ ∞ (h : E → F) := contMDiff_iff_contDiff.1 h.contMDiff
  have hK : IsClosed (C \ U) := (hC.diff hU).isClosed
  obtain ⟨χ, hχ1, hχ0, hχI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, E))
    (n := (⊤ : ℕ∞)) (s := C \ U) (t := N ∩ Pᶜ) hK
    (by
      rw [(hN.inter hP.isOpen_compl).interior_eq]
      exact fun z hz => ⟨hCN hz.1, fun hzP => hz.2 (hPU hzP)⟩)
  obtain ⟨O, hO, hKO, hOχ⟩ := mem_nhdsSet_iff_exists.1 hχ1
  have hχs : ContDiff ℝ ∞ (χ : E → ℝ) := contMDiff_iff_contDiff.1 χ.contMDiff
  refine ⟨fun z => g z + χ z • (h z - g z), ?_, ⟨U ∪ O, hU.union hO, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact hg.add (hχs.continuous.smul (hhs.continuous.sub hg))
  · intro z hz
    by_cases hzU : z ∈ U
    · exact Or.inl hzU
    · exact Or.inr (hKO ⟨hz, hzU⟩)
  · intro z hz
    apply ContDiffAt.contDiffWithinAt
    have hz' : z ∈ U ∨ z ∈ O := by
      rcases hz with hz | hz | hz
      · exact Or.inl hz
      · exact Or.inl hz
      · exact Or.inr hz
    rcases hz' with hz | hz
    · have hgz : ContDiffAt ℝ ∞ g z := hgU.contDiffAt (hU.mem_nhds hz)
      exact hgz.add (hχs.contDiffAt.smul (hhs.contDiffAt.sub hgz))
    · refine hhs.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds hz] with y hy
      have : χ y = 1 := hOχ hy
      simp [this]
  · intro z hz
    have : χ z = 0 := hχ0 z (fun hz' => hz'.2 hz)
    simp [this]
  · intro z hz
    have : χ z = 0 := hχ0 z (fun hz' => hz hz'.1)
    simp [this]
  · intro z
    have h1 : ‖h z - g z‖ < η := by
      have := hh z
      rwa [Metric.mem_ball, dist_eq_norm] at this
    have h2 : |χ z| ≤ 1 := abs_le.2 ⟨by linarith [(hχI z).1], (hχI z).2⟩
    calc ‖g z + χ z • (h z - g z) - g z‖ = |χ z| * ‖h z - g z‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖h z - g z‖ := by gcongr
      _ < η := by rwa [one_mul]


-- Reference GeneralPosition.lean:1542-1767; statement and proof unchanged.
omit [T2Space M] in
theorem exists_smooth_cell_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {τ : E} {F : E → M} (hF : Continuous F)
    (hper : ∀ z, F (z + τ) = F z) {U : Set E} (hU : IsOpen U) (hUper : ∀ z, z ∈ U ↔ z + τ ∈ U)
    (hFU : ContMDiffOn 𝓘(ℝ, E) I ∞ F U) {P : Set E} (hP : IsClosed P)
    (hPper : ∀ z, z ∈ P ↔ z + τ ∈ P) (hPU : P ⊆ U) {C N : Set E} (hC : IsCompact C)
    (hN : IsOpen N) (hCN : C ⊆ N) (hNc : IsCompact (closure N))
    (hdisj : ∀ k : ℤ, k ≠ 0 → ∀ z ∈ closure N, z + (k : ℝ) • τ ∉ closure N)
    {x₀ : M} (hNx₀ : F '' closure N ⊆ (chartAt H x₀).source)
    {𝒪 : Set (E × M)} (h𝒪 : IsOpen 𝒪) (h𝒪per : ∀ z y, (z, y) ∈ 𝒪 ↔ (z + τ, y) ∈ 𝒪)
    (hgraph : ∀ z, (z, F z) ∈ 𝒪) :
    ∃ F' : E → M, Continuous F' ∧ (∀ z, F' (z + τ) = F' z) ∧
      (∃ W : Set E, IsOpen W ∧ (∀ z, z ∈ W ↔ z + τ ∈ W) ∧ U ⊆ W ∧ C ⊆ W ∧
        ContMDiffOn 𝓘(ℝ, E) I ∞ F' W) ∧
      (∀ z ∈ P, F' z = F z) ∧ (∀ z, (∀ k : ℤ, z + (k : ℝ) • τ ∉ N) → F' z = F z) ∧
      ∀ z, (z, F' z) ∈ 𝒪 := by
  classical
  have hZ : ∀ p : E → Prop, (∀ z, p z ↔ p (z + τ)) →
      ∀ z (k : ℤ), p z ↔ p (z + (k : ℝ) • τ) := by
    intro p hp z k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih =>
      have he : z + ((i : ℤ) : ℝ) • τ + τ = z + (((i : ℤ) + 1 : ℤ) : ℝ) • τ := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      rw [ih, hp (z + ((i : ℤ) : ℝ) • τ), he]
    | pred i ih =>
      have he : z + ((-(i : ℤ) - 1 : ℤ) : ℝ) • τ + τ = z + ((-(i : ℤ) : ℤ) : ℝ) • τ := by
        push_cast; rw [sub_smul, one_smul]; abel
      rw [ih, hp (z + ((-(i : ℤ) - 1 : ℤ) : ℝ) • τ), he]
  rcases eq_or_ne τ 0 with hτ | hτ
  · subst hτ
    have hNe : ∀ z, z ∉ closure N := by
      intro z hz
      exact hdisj 1 one_ne_zero z hz (by simpa using hz)
    refine ⟨F, hF, hper, ⟨U, hU, hUper, subset_rfl, fun z hz => ?_, hFU⟩, fun _ _ => rfl,
      fun _ _ => rfl, hgraph⟩
    exact absurd (subset_closure (hCN hz)) (hNe z)
  set φ := extChartAt I x₀ with hφ
  have hTo : IsOpen φ.target := isOpen_extChartAt_target x₀
  set V : Set E := F ⁻¹' (chartAt H x₀).source with hV
  have hVo : IsOpen V := (chartAt H x₀).open_source.preimage hF
  have hNV : closure N ⊆ V := fun z hz => hNx₀ ⟨z, hz, rfl⟩
  have hsrc : ∀ z ∈ V, F z ∈ φ.source := fun z hz => by rw [hφ, extChartAt_source]; exact hz
  obtain ⟨N₂, hN₂o, hNN₂, hN₂V, -⟩ := exists_open_between_and_isCompact_closure hNc hVo hNV
  obtain ⟨ψ, hψs, -, hψsupp, hψ1⟩ :=
    exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, E) (n := ⊤) hN₂o isClosed_closure hNN₂
  have hψc : ContDiff ℝ ∞ ψ := contMDiff_iff_contDiff.mp hψs
  have htsV : tsupport ψ ⊆ V := by
    change closure (support ψ) ⊆ V
    rw [hψsupp]; exact hN₂V
  set g : E → (Fin n → ℝ) := fun z => ψ z • φ (F z) with hg
  have hgzero : ∀ z, z ∉ V → g =ᶠ[𝓝 z] 0 := by
    intro z hz
    have : z ∉ tsupport ψ := fun h => hz (htsV h)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp this] with w hw
    simp [hg, hw]
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    by_cases hz : z ∈ V
    · exact hψc.continuous.continuousAt.smul
        ((continuousAt_extChartAt' (hsrc z hz)).comp hF.continuousAt)
    · exact continuousAt_const.congr (hgzero z hz).symm
  have hgU : ContDiffOn ℝ ∞ g U := by
    intro z hzU
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hz : z ∈ V
    · have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) ∞ (φ ∘ F) z :=
        (contMDiffAt_extChartAt' hz).comp z (hFU.contMDiffAt (hU.mem_nhds hzU))
      exact hψc.contDiffAt.smul (contMDiffAt_iff_contDiffAt.mp h1)
    · exact contDiffAt_const.congr_of_eventuallyEq (hgzero z hz)
  have hgN : ∀ z ∈ closure N, g z = φ (F z) := fun z hz => by
    simp [hg, (hψ1 z).mp hz]
  set Ω : Set (E × (Fin n → ℝ)) :=
    (univ ×ˢ φ.target) ∩ (fun p => (p.1, φ.symm p.2)) ⁻¹' 𝒪 with hΩdef
  have hΩ : IsOpen Ω := by
    refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_univ.prod hTo) h𝒪
    exact continuous_fst.continuousOn.prodMk
      ((continuousOn_extChartAt_symm x₀).comp continuous_snd.continuousOn fun p hp => hp.2)
  have hK₀ : IsCompact ((fun z => (z, g z)) '' closure N) :=
    hNc.image (continuous_id.prodMk hgc)
  have hK₀Ω : (fun z => (z, g z)) '' closure N ⊆ Ω := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨⟨trivial, ?_⟩, ?_⟩
    · change g z ∈ φ.target
      rw [hgN z hz]; exact φ.map_source (hsrc z (hNV hz))
    · change (z, φ.symm (g z)) ∈ 𝒪
      rw [hgN z hz, φ.left_inv (hsrc z (hNV hz))]; exact hgraph z
  obtain ⟨δ, hδ, hδΩ⟩ := hK₀.exists_thickening_subset_open hΩ hK₀Ω
  obtain ⟨N₁, hN₁o, hCN₁, hN₁N, hN₁c⟩ := exists_open_between_and_isCompact_closure hC hN hCN
  obtain ⟨g', hg'c, ⟨W₀, hW₀o, hCW₀, hg'W⟩, hg'P, hg'N, hg'η⟩ :=
    exists_smooth_rel_euclid hgc hU hgU hP hPU hC hN₁o hCN₁ hδ
  have f1 : ∀ w ∈ closure N, g' w ∈ φ.target ∧ (w, φ.symm (g' w)) ∈ 𝒪 := by
    intro w hw
    have h : (w, g' w) ∈ Ω := hδΩ (Metric.mem_thickening_iff.mpr
      ⟨(w, g w), ⟨w, hw, rfl⟩, by rw [Prod.dist_eq, dist_self, dist_eq_norm]; exact max_lt hδ (hg'η w)⟩)
    exact ⟨h.1.2, h.2⟩
  have f2 : ∀ w ∈ closure N, w ∉ N₁ → φ.symm (g' w) = F w := by
    intro w hw hw'
    rw [hg'N w hw', hgN w hw, φ.left_inv (hsrc w (hNV hw))]
  have f3 : ∀ w ∈ closure N, w ∈ P → φ.symm (g' w) = F w := by
    intro w hw hw'
    rw [hg'P w hw', hgN w hw, φ.left_inv (hsrc w (hNV hw))]
  have huniq : ∀ z (k k' : ℤ), z + (k : ℝ) • τ ∈ closure N → z + (k' : ℝ) • τ ∈ closure N →
      k = k' := by
    intro z k k' hk hk'
    by_contra hne
    have he : z + (k : ℝ) • τ + ((k' - k : ℤ) : ℝ) • τ = z + (k' : ℝ) • τ := by
      push_cast; rw [sub_smul]; abel
    exact hdisj (k' - k) (sub_ne_zero.mpr (Ne.symm hne)) _ hk (he ▸ hk')
  let F' : E → M := fun z =>
    if h : ∃ k : ℤ, z + (k : ℝ) • τ ∈ closure N then φ.symm (g' (z + (h.choose : ℝ) • τ))
    else F z
  have hF'eq : ∀ z (k : ℤ), z + (k : ℝ) • τ ∈ closure N →
      F' z = φ.symm (g' (z + (k : ℝ) • τ)) := by
    intro z k hk
    change (if h : ∃ k : ℤ, z + (k : ℝ) • τ ∈ closure N then
      φ.symm (g' (z + (h.choose : ℝ) • τ)) else F z) = _
    split_ifs with h
    · rw [huniq z _ _ h.choose_spec hk]
    · exact absurd ⟨k, hk⟩ h
  have hF'else : ∀ z, (¬ ∃ k : ℤ, z + (k : ℝ) • τ ∈ closure N) → F' z = F z := by
    intro z h
    change (if h : ∃ k : ℤ, z + (k : ℝ) • τ ∈ closure N then
      φ.symm (g' (z + (h.choose : ℝ) • τ)) else F z) = _
    split_ifs
    rfl
  have hFk : ∀ z (k : ℤ), F (z + (k : ℝ) • τ) = F z := fun z k =>
    ((hZ (fun w => F w = F z) (fun w => by simp only [hper]) z k).mp rfl)
  have L1 : ∀ z (k : ℤ), z + (k : ℝ) • τ ∈ N →
      F' =ᶠ[𝓝 z] fun w => φ.symm (g' (w + (k : ℝ) • τ)) := by
    intro z k hk
    have ho : IsOpen ((fun w => w + (k : ℝ) • τ) ⁻¹' N) := hN.preimage (continuous_add_const _)
    filter_upwards [ho.mem_nhds hk] with w hw
    exact hF'eq w k (subset_closure hw)
  have hO₁ : IsOpen {z : E | ¬ ∃ k : ℤ, z + (k : ℝ) • τ ∈ closure N₁} := by
    have h := isOpen_periodic_imp (X := E) hτ hN₁c isOpen_empty
    have h2 := h.preimage (continuous_id.prodMk continuous_id)
    convert h2 using 1
    ext z; simp
  have L2 : ∀ z, (∀ k : ℤ, z + (k : ℝ) • τ ∉ N) → F' =ᶠ[𝓝 z] F := by
    intro z hz
    have hz1 : z ∈ {z : E | ¬ ∃ k : ℤ, z + (k : ℝ) • τ ∈ closure N₁} :=
      fun ⟨k, hk⟩ => hz k (hN₁N hk)
    filter_upwards [hO₁.mem_nhds hz1] with w hw
    by_cases h : ∃ k : ℤ, w + (k : ℝ) • τ ∈ closure N
    · obtain ⟨k, hk⟩ := h
      rw [hF'eq w k hk, f2 _ hk (fun h' => hw ⟨k, subset_closure h'⟩), hFk]
    · exact hF'else w h
  refine ⟨F', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine continuous_iff_continuousAt.mpr fun z => ?_
    by_cases h : ∃ k : ℤ, z + (k : ℝ) • τ ∈ N
    · obtain ⟨k, hk⟩ := h
      refine ContinuousAt.congr ?_ (L1 z k hk).symm
      exact ContinuousAt.comp (g := φ.symm) (f := fun w => g' (w + (k : ℝ) • τ))
        (continuousAt_extChartAt_symm'' (f1 _ (subset_closure hk)).1)
        (hg'c.comp (continuous_add_const ((k : ℝ) • τ))).continuousAt
    · replace h := not_exists.mp h
      exact hF.continuousAt.congr (L2 z h).symm
  · intro z
    by_cases h : ∃ k : ℤ, z + (k : ℝ) • τ ∈ closure N
    · obtain ⟨k, hk⟩ := h
      have he : z + τ + ((k - 1 : ℤ) : ℝ) • τ = z + (k : ℝ) • τ := by
        push_cast; rw [sub_smul, one_smul]; abel
      rw [hF'eq z k hk, hF'eq (z + τ) (k - 1) (he ▸ hk), he]
    · have h' : ¬ ∃ k : ℤ, z + τ + (k : ℝ) • τ ∈ closure N := by
        rintro ⟨k, hk⟩
        have he : z + τ + (k : ℝ) • τ = z + ((k + 1 : ℤ) : ℝ) • τ := by
          push_cast; rw [add_smul, one_smul]; abel
        exact h ⟨k + 1, he ▸ hk⟩
      rw [hF'else z h, hF'else _ h', hper]
  · refine ⟨U ∪ ⋃ k : ℤ, (fun z => z + (k : ℝ) • τ) ⁻¹' (W₀ ∩ N), ?_, ?_,
      subset_union_left, ?_, ?_⟩
    · exact hU.union (isOpen_iUnion fun k => (hW₀o.inter hN).preimage (continuous_add_const _))
    · intro z
      simp only [mem_union, mem_iUnion, mem_preimage]
      refine or_congr (hUper z) ⟨fun ⟨k, hk⟩ => ⟨k - 1, ?_⟩, fun ⟨k, hk⟩ => ⟨k + 1, ?_⟩⟩
      · have he : z + τ + ((k - 1 : ℤ) : ℝ) • τ = z + (k : ℝ) • τ := by
          push_cast; rw [sub_smul, one_smul]; abel
        rwa [he]
      · have he : z + ((k + 1 : ℤ) : ℝ) • τ = z + τ + (k : ℝ) • τ := by
          push_cast; rw [add_smul, one_smul]; abel
        rwa [he]
    · intro z hz
      refine Or.inr (mem_iUnion.mpr ⟨0, ?_⟩)
      simp only [mem_preimage, Int.cast_zero, zero_smul, add_zero]
      exact ⟨hCW₀ hz, hCN hz⟩
    · intro z hz
      refine ContMDiffAt.contMDiffWithinAt ?_
      by_cases h : ∃ k : ℤ, z + (k : ℝ) • τ ∈ N
      · obtain ⟨k, hk⟩ := h
        have hkUW : z + (k : ℝ) • τ ∈ U ∪ W₀ := by
          rcases hz with hzU | hz
          · exact Or.inl ((hZ (· ∈ U) hUper z k).mp hzU)
          · obtain ⟨k', hk'⟩ := mem_iUnion.mp hz
            have : k' = k := huniq z k' k (subset_closure hk'.2) (subset_closure hk)
            subst this
            exact Or.inr hk'.1
        have hgd : ContDiffAt ℝ ∞ (fun w => g' (w + (k : ℝ) • τ)) z :=
          (hg'W.contDiffAt ((hU.union hW₀o).mem_nhds hkUW)).comp z
            (contDiffAt_id.add contDiffAt_const)
        have hsym : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) I ∞ φ.symm (g' (z + (k : ℝ) • τ)) :=
          (contMDiffOn_extChartAt_symm x₀).contMDiffAt
            (hTo.mem_nhds (f1 _ (subset_closure hk)).1)
        exact (hsym.comp z hgd.contMDiffAt).congr_of_eventuallyEq (L1 z k hk)
      · replace h := not_exists.mp h
        have hzU : z ∈ U := by
          rcases hz with hzU | hz
          · exact hzU
          · obtain ⟨k', hk'⟩ := mem_iUnion.mp hz
            exact absurd hk'.2 (h k')
        exact (hFU.contMDiffAt (hU.mem_nhds hzU)).congr_of_eventuallyEq (L2 z h)
  · intro z hz
    by_cases h : ∃ k : ℤ, z + (k : ℝ) • τ ∈ closure N
    · obtain ⟨k, hk⟩ := h
      rw [hF'eq z k hk, f3 _ hk ((hZ (· ∈ P) hPper z k).mp hz), hFk]
    · exact hF'else z h
  · intro z hz
    exact (L2 z hz).eq_of_nhds
  · intro z
    by_cases h : ∃ k : ℤ, z + (k : ℝ) • τ ∈ closure N
    · obtain ⟨k, hk⟩ := h
      rw [hF'eq z k hk]
      exact (hZ (fun w => (w, φ.symm (g' (z + (k : ℝ) • τ))) ∈ 𝒪)
        (fun w => h𝒪per w _) z k).mpr (f1 _ hk).2
    · rw [hF'else z h]; exact hgraph z


-- Reference GeneralPosition.lean:1768-1868; statement and proof unchanged.
omit [T2Space M] in
theorem exists_smooth_loop_approx {γ₀ : ℝ → M} (hγ : Continuous γ₀) (hper : Periodic γ₀ 1)
    {U P : Set ℝ} (hU : IsOpen U) (hUper : ∀ t, t ∈ U ↔ t + 1 ∈ U)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ₀ U) (hP : IsClosed P) (hPper : ∀ t, t ∈ P ↔ t + 1 ∈ P)
    (hPU : P ⊆ U) {O : Set (M × M)} (hO : IsOpen O) (hdiag : ∀ x, (x, x) ∈ O) :
    ∃ γ₁ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ₁ ∧ Periodic γ₁ 1 ∧ (∀ t ∈ P, γ₁ t = γ₀ t) ∧
      ∀ t, (γ₀ t, γ₁ t) ∈ O := by
  have hZper : ∀ S : Set ℝ, (∀ z, z ∈ S ↔ z + 1 ∈ S) → ∀ (k : ℤ) (z : ℝ), z ∈ S ↔ z + k ∈ S := by
    intro S hS k
    induction k using Int.induction_on with
    | zero => intro z; simp
    | succ i ih =>
      intro z
      rw [ih z, hS (z + (i : ℤ))]
      push_cast; ring_nf
    | pred i ih =>
      intro z
      rw [ih z, hS (z + ((-(i : ℤ) - 1 : ℤ) : ℝ))]
      push_cast; ring_nf
  obtain ⟨m, C, N, x, hCc, hNo, hCN, hNc, -, hNG, hNdiam, -, hKcov⟩ :=
    exists_small_cells (E := ℝ) (X := M) hγ (fun y => (chartAt H y).source)
      (fun y => ⟨(chartAt H y).open_source, mem_chart_source H y⟩)
      (isCompact_Icc.diff hU) isOpen_univ (subset_univ _) (by norm_num : (0 : ℝ) < 1 / 2)
  set 𝒪₀ : Set (ℝ × M) := {q | (γ₀ q.1, q.2) ∈ O} ∩
    ⋂ j : Fin m, {q : ℝ × M | (∃ k : ℤ, q.1 + (k : ℝ) • (1 : ℝ) ∈ closure (N j)) →
      q.2 ∈ (chartAt H (x j)).source} with h𝒪₀def
  have h𝒪₀ : IsOpen 𝒪₀ := by
    refine IsOpen.inter ?_ (isOpen_iInter_of_finite fun j => ?_)
    · exact hO.preimage ((hγ.comp continuous_fst).prodMk continuous_snd)
    · exact isOpen_periodic_imp (E := ℝ) (X := M) (τ := (1 : ℝ)) one_ne_zero (hNc j)
        (chartAt H (x j)).open_source
  have h𝒪₀per : ∀ z y, (z, y) ∈ 𝒪₀ ↔ (z + 1, y) ∈ 𝒪₀ := by
    intro z y
    simp only [h𝒪₀def, mem_inter_iff, mem_ofPred_eq, mem_iInter, smul_eq_mul, mul_one]
    rw [hper z]
    refine and_congr Iff.rfl (forall_congr' fun j => imp_congr ?_ Iff.rfl)
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k - 1, by push_cast; convert hk using 1; ring⟩
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, by push_cast; convert hk using 1; ring⟩
  have hγ₀𝒪 : ∀ z, (z, γ₀ z) ∈ 𝒪₀ := by
    intro z
    refine ⟨hdiag _, ?_⟩
    simp only [mem_iInter, mem_ofPred_eq]
    rintro j ⟨k, hk⟩
    have h1 : γ₀ (z + (k : ℝ) • (1 : ℝ)) = γ₀ z := by
      simpa [smul_eq_mul, mul_one] using hper.int_mul k z
    rw [← h1]
    exact hNG j ⟨_, hk, rfl⟩
  have key : ∀ j : ℕ, j ≤ m → ∃ γ : ℝ → M, Continuous γ ∧ (∀ z, γ (z + 1) = γ z) ∧
      (∃ W : Set ℝ, IsOpen W ∧ (∀ z, z ∈ W ↔ z + 1 ∈ W) ∧ U ⊆ W ∧
        (∀ i : Fin m, (i : ℕ) < j → C i ⊆ W) ∧ ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ W) ∧
      (∀ z ∈ P, γ z = γ₀ z) ∧ ∀ z, (z, γ z) ∈ 𝒪₀ := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨γ₀, hγ, hper, ⟨U, hU, hUper, subset_rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
        hsm⟩, fun z _ => rfl, hγ₀𝒪⟩
    | succ j ih =>
      intro hj
      obtain ⟨γ, hγc, hγper, ⟨W, hWo, hWper, hUW, hCW, hγW⟩, hγP, hγ𝒪⟩ := ih (by omega)
      set j' : Fin m := ⟨j, by omega⟩ with hj'
      have hdisj : ∀ k : ℤ, k ≠ 0 → ∀ z ∈ closure (N j'),
          z + (k : ℝ) • (1 : ℝ) ∉ closure (N j') := by
        intro k hk z hz hz'
        have h1 := hNdiam j' z hz _ hz'
        have h2 : (1 : ℝ) ≤ |(k : ℝ)| := by
          have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
          exact_mod_cast this
        rw [smul_eq_mul, mul_one, sub_add_cancel_left, Real.norm_eq_abs, abs_neg] at h1
        linarith
      have hNx : γ '' closure (N j') ⊆ (chartAt H (x j')).source := by
        rintro _ ⟨z, hz, rfl⟩
        have := (hγ𝒪 z).2
        simp only [mem_iInter, mem_ofPred_eq] at this
        exact this j' ⟨0, by simpa using hz⟩
      obtain ⟨γ', hγ'c, hγ'per, ⟨W', hW'o, hW'per, hWW', hCW', hγ'W'⟩, hγ'P, -, hγ'𝒪⟩ :=
        exists_smooth_cell_step (I := I) (τ := (1 : ℝ)) hγc hγper hWo hWper hγW hP hPper
          (hPU.trans hUW) (hCc j') (hNo j') (hCN j') (hNc j') hdisj hNx h𝒪₀ h𝒪₀per hγ𝒪
      refine ⟨γ', hγ'c, hγ'per, ⟨W', hW'o, hW'per, hUW.trans hWW', fun i hi => ?_, hγ'W'⟩,
        fun z hz => (hγ'P z hz).trans (hγP z hz), hγ'𝒪⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact (hCW i hi).trans hWW'
      · have : i = j' := Fin.ext hi
        rw [this]; exact hCW'
  obtain ⟨γ₁, -, hγ₁per, ⟨W, -, hWper, hUW, hCW, hγ₁W⟩, hγ₁P, hγ₁𝒪⟩ := key m le_rfl
  have hWuniv : W = univ := by
    refine eq_univ_of_forall fun t => ?_
    have ht : t = Int.fract t + (⌊t⌋ : ℝ) := by rw [← Int.self_sub_floor]; ring
    rw [ht, ← hZper W hWper ⌊t⌋ (Int.fract t)]
    by_cases hfU : Int.fract t ∈ U
    · exact hUW hfU
    · have hK : Int.fract t ∈ Icc (0 : ℝ) 1 \ U :=
        ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hfU⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hKcov hK)
      exact hCW i i.isLt (interior_subset hi)
  refine ⟨γ₁, ?_, hγ₁per, hγ₁P, fun t => (hγ₁𝒪 t).1⟩
  rw [← contMDiffOn_univ, ← hWuniv]
  exact hγ₁W

end
end IndexOnePartner
end DifferentialGeometry.Topology
