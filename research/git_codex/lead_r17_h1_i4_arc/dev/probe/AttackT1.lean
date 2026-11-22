import I4UHomotopicHalfArc
import I4CHalfArc
import I4CHalfCollar
import ARCAssembly
import ARCActualConnector

/-! T1 Independent Attack Probe on `I4U.I4HomotopicHalfArcLeaf` (zero sorry) -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical unitInterval

namespace AttackT1
open Poincare4D Poincare4D.H1 Poincare4D.H1.Handle Poincare4D.H1.Handle.I4C
open Poincare4D.H1.Handle.I4S Poincare4D.H1.Handle.I4T Poincare4D.H1.Handle.I4U
open Poincare4D.H1.Handle.H1I2 Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

-- T1.2: Any compact K ⊆ band R m b₂ admits open O with K ⊆ O ∧ closure O ⊆ band R m b₂.
theorem t1_band_open_room (R : OriginalRealization U) {m b₂ : ℕ}
    {K : Set (W U)} (hK : IsCompact K) (hKB : K ⊆ band R m b₂) :
    ∃ O : Set (W U), IsOpen O ∧ K ⊆ O ∧ closure O ⊆ band R m b₂ := by
  have : LocallyCompactSpace (W U) := ActualImprovedCompactEndComponents.actual_locallyCompactSpace
  obtain ⟨O, hO, hKO, hOcl, _⟩ :=
    exists_open_between_and_isCompact_closure hK (isOpen_band R m b₂) hKB
  exact ⟨O, hO, hKO, hOcl⟩

-- T1.1: Near ANY x₀ ∈ frontierSide s X ∩ O (open O), there exists a distinct point b ∈ frontierSide s X ∩ O
-- connected to x₀ by a path in frontierSide s X ∩ O (and hence a valid .half s k=1 HandleSiteR2 in O)!
-- Uses ARC.level_product_chart_via_straightening on the face chart of sideSet U s.
private theorem side_face_chart (s : Side) (q : sideSet U s) :
    ∃ (e : OpenPartialHomeomorph (sideSet U s) Euclidean4),
      q ∈ e.source ∧
      ContMDiffOn 𝓘(ℝ, Euclidean4) nativeModel ∞ (fun z => (e.symm z).val) e.target ∧
      (∀ (c : ℝ → sideSet U s) (S : Set ℝ),
        ContMDiffOn 𝓘(ℝ) nativeModel ∞ (fun t => (c t).val) S →
        MapsTo c S e.source → ContDiffOn ℝ ∞ (e ∘ c) S) := by
  cases s with
  | bottom =>
    let b := bottom (U : Set P)
    have hbe : Topology.IsEmbedding b := Topology.IsEmbedding.of_comp ha_bottom_smooth.continuous
      (haPi_smooth (U := U)).continuous Topology.IsEmbedding.id
    let j : P ≃ₜ sideSet U .bottom := hbe.toHomeomorph
    have hji : ∀ z : sideSet U .bottom, j.symm z = haPi U z.val := fun z => by
      have he : (j (j.symm z)).val = z.val := congrArg Subtype.val (j.apply_symm_apply z)
      exact congrArg (haPi U) he
    have hx : (𝓘(ℝ, Euclidean4)).IsInteriorPoint (j.symm q) := by
      change j.symm q ∈ (𝓘(ℝ, Euclidean4)).interior P
      rw [ModelWithCorners.interior_eq_univ]; trivial
    obtain ⟨d, hd, _, _, _⟩ := DifferentialGeometry.Topology.Manifold.exists_interior_coordinates hx
    let e := j.symm.toOpenPartialHomeomorph.trans d.toOpenPartialHomeomorph
    refine ⟨e, ⟨mem_univ _, hd⟩,
      ((ha_bottom_smooth (U := U)).comp_contMDiffOn d.symm.contMDiffOn).mono (fun _ hz => hz.1),
      fun c S hc hsrc => contMDiffOn_iff_contDiffOn.mp (d.contMDiffOn.comp (f := j.symm ∘ c)
        (by have heq : j.symm ∘ c = haPi U ∘ fun t => (c t).val := funext fun t => hji (c t)
            rw [heq]; exact (haPi_smooth (U := U)).comp_contMDiffOn hc) (fun t ht => (hsrc ht).2))⟩
  | top =>
    let b : U → W U := fun p => top (U : Set P) p
    have hbe : Topology.IsEmbedding b := Topology.IsEmbedding.of_comp ha_top_smooth.continuous
      (haPi_smooth (U := U)).continuous Topology.IsEmbedding.subtypeVal
    let j : U ≃ₜ sideSet U .top := hbe.toHomeomorph
    have hji : ∀ z : sideSet U .top, (j.symm z).val = haPi U z.val := fun z => by
      have he : (j (j.symm z)).val = z.val := congrArg Subtype.val (j.apply_symm_apply z)
      exact congrArg (haPi U) he
    have hx : (𝓘(ℝ, Euclidean4)).IsInteriorPoint (j.symm q) := by
      change j.symm q ∈ (𝓘(ℝ, Euclidean4)).interior U
      rw [ModelWithCorners.interior_eq_univ]; trivial
    obtain ⟨d, hd, _, _, _⟩ := DifferentialGeometry.Topology.Manifold.exists_interior_coordinates hx
    let e := j.symm.toOpenPartialHomeomorph.trans d.toOpenPartialHomeomorph
    refine ⟨e, ⟨mem_univ _, hd⟩,
      ((ha_top_smooth (U := U)).comp_contMDiffOn d.symm.contMDiffOn).mono (fun _ hz => hz.1),
      fun c S hc hsrc => contMDiffOn_iff_contDiffOn.mp (d.contMDiffOn.comp (f := j.symm ∘ c)
        (fun t ht => (ContMDiffWithinAt.subtypeVal_comp_iff U (j.symm ∘ c) S t).mp (by
          have heq : Subtype.val ∘ (j.symm ∘ c) = haPi U ∘ fun t => (c t).val := funext fun t => hji (c t)
          rw [heq]; exact (haPi_smooth (U := U)).comp_contMDiffOn hc t ht)) (fun t ht => (hsrc ht).2))⟩

theorem t1_exists_nearby_distinct_frontierSide {X O : Set (W U)} (N : NeatFrontier U X)
    (hO : IsOpen O) {s : Side} (x₀ : frontierSide s X) (hxO : x₀.val ∈ O) :
    ∃ (b : frontierSide s X) (β : Path x₀.val b.val),
      x₀.val ≠ b.val ∧ ∀ t, β t ∈ frontierSide s X ∧ β t ∈ O := by
  let q : sideSet U s := ⟨x₀.val, x₀.property.2⟩
  obtain ⟨e0, hqe0, hinv0, hcs0⟩ := side_face_chart s q
  have hx_eq : N.ρ x₀.val = N.c := (neat_frontier_eq N).subset x₀.property.1
  obtain ⟨R_c, _, hxR, ε₀, hε₀, ⟨C⟩⟩ :=
    hcCompactLevelCollarsTarget_holds X N {x₀.val} isCompact_singleton
      (fun w hw => by rw [mem_singleton_iff.mp hw]; exact hx_eq)
  have hqR : x₀.val ∈ R_c := hxR (mem_singleton _)
  let γ : ℝ → W U := fun t => C.fflow (x₀.val, t)
  let J := Ioo (-ε₀) ε₀
  have hI0 : (0 : ℝ) ∈ J := ⟨by linarith, hε₀⟩
  have hγ0 : γ 0 = x₀.val := C.fflow_zero x₀.val hqR
  have hγs : ContMDiffOn 𝓘(ℝ) nativeModel ∞ γ J :=
    C.fflow_smooth.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun t ht => ⟨hqR, ht⟩)
  have hγlevel (t : ℝ) (ht : t ∈ J) : N.ρ (γ t) = N.c + t := by
    simpa [γ, hx_eq] using C.fflow_level x₀.val hqR t ht
  have hγside (t : ℝ) (ht : t ∈ J) : γ t ∈ sideSet U s :=
    (C.fflow_strata x₀.val hqR t ht s).mpr x₀.property.2
  let κ : ℝ → sideSet U s := fun t => if ht : t ∈ J then ⟨γ t, hγside t ht⟩ else q
  have hκeq (t : ℝ) (ht : t ∈ J) : (κ t).val = γ t := by simp [κ, ht]
  have hκ0 : κ 0 = q := Subtype.ext ((hκeq 0 hI0).trans hγ0)
  have hκs : ContMDiffOn 𝓘(ℝ) nativeModel ∞ (fun t => (κ t).val) J := hγs.congr hκeq
  have hκc : ContinuousAt κ 0 := Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    (hκs.contMDiffAt (isOpen_Ioo.mem_nhds hI0)).continuousAt
  have hJ₁ : κ ⁻¹' e0.source ∈ 𝓝 (0 : ℝ) :=
    hκc.preimage_mem_nhds (e0.open_source.mem_nhds (hκ0.symm ▸ hqe0))
  have hJ₂ : κ ⁻¹' (Subtype.val ⁻¹' O) ∈ 𝓝 (0 : ℝ) :=
    hκc.preimage_mem_nhds ((hO.preimage continuous_subtype_val).mem_nhds (by change (κ 0).val ∈ O; rw [hκ0]; exact hxO))
  obtain ⟨r, hr, hrSub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (isOpen_Ioo.mem_nhds hI0) (Filter.inter_mem hJ₁ hJ₂))
  let S := e0.target ∩ (fun z => (e0.symm z).val) ⁻¹' O
  have hS : IsOpen S := hinv0.continuousOn.isOpen_inter_preimage e0.open_target hO
  let g : Euclidean4 → ℝ := fun z => N.ρ (e0.symm z).val - N.c
  have hg : ContDiffOn ℝ ∞ g e0.target :=
    (contMDiffOn_iff_contDiffOn.mp (N.smooth.comp_contMDiffOn hinv0)).sub contDiffOn_const
  have ha : ContDiffOn ℝ ∞ (e0 ∘ κ) (ball (0 : ℝ) r) :=
    hcs0 κ _ (hκs.mono fun t ht => (hrSub ht).1) (fun t ht => (hrSub ht).2.1)
  have haT : MapsTo (e0 ∘ κ) (ball (0 : ℝ) r) S := fun t ht =>
    ⟨e0.map_source (hrSub ht).2.1, by change (e0.symm (e0 (κ t))).val ∈ O; rw [e0.left_inv (hrSub ht).2.1]; exact (hrSub ht).2.2⟩
  have hga : ∀ t ∈ ball (0 : ℝ) r, g ((e0 ∘ κ) t) = t := fun t ht => by
    change N.ρ (e0.symm (e0 (κ t))).val - N.c = t
    rw [e0.left_inv (hrSub ht).2.1, hκeq t (hrSub ht).1, hγlevel t (hrSub ht).1]; ring
  obtain ⟨e1, he1T, he10, he1center, _, _, he1level, _⟩ :=
    ARC.level_product_chart_via_straightening 3 (by simp [Euclidean4]) hS (hg.mono inter_subset_left)
      isOpen_ball (mem_ball_self hr) ha haT hga
  let f := e0.trans e1
  have h0f : ((0 : EuclideanSpace ℝ (Fin 3)), (0 : ℝ)) ∈ f.target :=
    ⟨he1center ▸ e1.map_source he10, (he1T (e1.map_target (he1center ▸ e1.map_source he10))).1⟩
  have hf0 : f.symm (0, 0) = q := by
    have hqfs : q ∈ f.source := ⟨hqe0, by rw [← hκ0]; exact he10⟩
    have hfq : f q = (0, 0) := by change e1 (e0 q) = (0, 0); rw [← hκ0]; exact he1center
    rw [← hfq, f.left_inv hqfs]
  obtain ⟨ρ, hρ0, hρsub⟩ := Metric.isOpen_iff.mp f.open_target (0, 0) h0f
  let v₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (ρ / 2)
  have hv₁_norm : ‖v₁‖ = ρ / 2 := by
    rw [show v₁ = PiLp.single 2 0 (ρ / 2) from rfl, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hρ0)]
  have hseg_in (t : unitInterval) : ((t : ℝ) • v₁, (0 : ℝ)) ∈ f.target := by
    apply hρsub
    rw [mem_ball, dist_eq_norm, Prod.mk_sub_mk, sub_zero, sub_zero, Prod.norm_def, norm_zero,
      max_eq_left (norm_nonneg _), norm_smul, Real.norm_of_nonneg t.property.1, hv₁_norm]
    nlinarith [t.property.2]
  have hseg_mem (t : unitInterval) : (f.symm ((t : ℝ) • v₁, 0)).val ∈ frontierSide s X ∧
      (f.symm ((t : ℝ) • v₁, 0)).val ∈ O := by
    have hft := hseg_in t
    have hfs := f.map_target hft
    have he1s : e0 (f.symm ((t : ℝ) • v₁, 0)) ∈ e1.source := hfs.2
    have hOmem : (e0.symm (e0 (f.symm ((t : ℝ) • v₁, 0)))).val ∈ O := (he1T he1s).2
    rw [e0.left_inv hfs.1] at hOmem
    have hlev := he1level _ he1s
    have hfeq : e1 (e0 (f.symm ((t : ℝ) • v₁, 0))) = ((t : ℝ) • v₁, 0) := f.right_inv hft
    change (e1 (e0 (f.symm ((t : ℝ) • v₁, 0)))).2 = N.ρ (e0.symm (e0 (f.symm ((t : ℝ) • v₁, 0)))).val - N.c at hlev
    rw [hfeq, e0.left_inv hfs.1] at hlev
    have hρeq : N.ρ (f.symm ((t : ℝ) • v₁, 0)).val = N.c := by linarith
    exact ⟨⟨(neat_frontier_eq N).symm.subset hρeq, (f.symm ((t : ℝ) • v₁, 0)).property⟩, hOmem⟩
  have h1_mem : (f.symm (v₁, 0)).val ∈ frontierSide s X ∧ (f.symm (v₁, 0)).val ∈ O := by
    simpa using hseg_mem 1
  let b : frontierSide s X := ⟨(f.symm (v₁, 0)).val, h1_mem.1⟩
  have hne : x₀.val ≠ b.val := by
    intro heq
    have hqeq : f.symm (0, 0) = f.symm (v₁, 0) := Subtype.ext (by rw [hf0]; exact heq)
    have h01 := f.symm.injOn h0f (by simpa using hseg_in 1) hqeq
    have hv0 : (0 : EuclideanSpace ℝ (Fin 3)) = v₁ := congrArg Prod.fst h01
    have := congrArg norm hv0; rw [norm_zero, hv₁_norm] at this; linarith
  let seg_cont : Continuous (fun t : unitInterval => (f.symm ((t : ℝ) • v₁, 0)).val) :=
    continuous_subtype_val.comp (f.symm.continuousOn.comp_continuous
      ((continuous_subtype_val.smul continuous_const).prodMk continuous_const) hseg_in)
  refine ⟨b, ⟨⟨fun t => (f.symm ((t : ℝ) • v₁, 0)).val, seg_cont⟩,
    by simp [hf0, q], by simp [b]⟩, hne, hseg_mem⟩

-- T1.1 corollary: Constant loop AND any frontierSide loop satisfy I4HomotopicHalfArcLeaf (both signs n=1 and n=2)!
theorem t1_frontierSide_loop_satisfies_leaf (R : OriginalRealization U) {m n b₂ : ℕ}
    {X : Set (W U)} (N : NeatFrontier U X) (hState : Stage2FixedBandState R m n b₂ X)
    (x₀ : frontierSide (minusSide n) X)
    (δ : Path (⟨x₀.val, ⟨(neat_isClosed N).frontier_subset x₀.property.1, hState.2.2.1 x₀.property.1⟩, x₀.property.2⟩ :
      (X ∩ band R m b₂ ∩ sideSet U (minusSide n) : Set (W U)))
      ⟨x₀.val, ⟨(neat_isClosed N).frontier_subset x₀.property.1, hState.2.2.1 x₀.property.1⟩, x₀.property.2⟩)
    (hδF : ∀ t, (δ t).val ∈ frontier X) :
    ∃ (S : Fin 1 → HandleSiteR2 X N .subtract),
      (S 0).placement = .half (minusSide n) ∧ (S 0).k = 1 ∧
      ∃ O : Set (W U), IsOpen O ∧ (S 0).disk ⊆ O ∧ closure O ⊆ band R m b₂ ∧
        ∃ δ' : Path _ _, (∀ t, (δ' t).val ∈ frontier X ∪ (S 0).disk) ∧ Path.Homotopic δ δ' := by
  obtain ⟨O, hO, hxO, hOcl⟩ := t1_band_open_room R isCompact_singleton
    (singleton_subset_iff.mpr (hState.2.2.1 x₀.property.1))
  obtain ⟨b, β, hne, hβ⟩ := t1_exists_nearby_distinct_frontierSide N hO x₀ (hxO (mem_singleton _))
  have hjoin : JoinedIn (X ∩ sideSet U (minusSide n) ∩ O) x₀.val b.val :=
    ⟨β, fun t => ⟨⟨(neat_isClosed N).frontier_subset (hβ t).1.1, (hβ t).1.2⟩, (hβ t).2⟩⟩
  have hbO : b.val ∈ O := by simpa using (hβ 1).2
  obtain ⟨A, hpA, hsuppA, _, _⟩ := exists_half_arcRequest_of_joined N hO
    (hxO (mem_singleton _)) hbO hne hjoin
  obtain ⟨S0, hk1, hpl, hdisk, _, _, _⟩ := singleHalfOneSite_of_arcRequest N A hpA
  rw [hsuppA] at hdisk
  exact ⟨fun _ => S0, hpl, hk1, O, hO, hdisk, hOcl, δ, fun t => Or.inl (hδF t), Path.Homotopic.refl δ⟩

-- T1.4: S.disk ⊆ X ∩ band R m b₂ ∩ sideSet U s
theorem t1_site_disk_in_subtype (R : OriginalRealization U) {m b₂ : ℕ} {s : Side}
    {X O : Set (W U)} (N : NeatFrontier U X)
    (S : HandleSiteR2 X N .subtract) (hp : S.placement = .half s)
    (hSO : S.disk ⊆ O) (hOcl : closure O ⊆ band R m b₂) :
    S.disk ⊆ X ∩ band R m b₂ ∩ sideSet U s := by
  intro w hw
  have hwO : w ∈ band R m b₂ := hOcl (subset_closure (hSO hw))
  have hwS : w ∈ sideSet U s := by
    have h := S.in_stratum; unfold HandleSiteR2.disk at hw; rw [hp] at h hw; exact h hw
  have hwX : w ∈ X := by
    obtain ⟨v, hv, rfl⟩ := hw
    by_cases ha : v ∈ attachArc S.placement S.k
    · exact (neat_isClosed N).frontier_subset (S.attaching ⟨v, ha, rfl⟩)
    · exact interior_subset (S.side ⟨v, ⟨hv, ha⟩, rfl⟩)
  exact ⟨⟨hwX, hwO⟩, hwS⟩

-- T1.5: HandleResultR2 X N .subtract S O is ALWAYS nonempty for single-site S with (S 0).disk ⊆ O
theorem t1_handleResult_nonempty {X O : Set (W U)} (N : NeatFrontier U X)
    (S : Fin 1 → HandleSiteR2 X N .subtract) (hO : IsOpen O) (hSO : (S 0).disk ⊆ O) :
    Nonempty (HandleResultR2 X N .subtract S O) :=
  handleNeatTargetR2_holds .subtract X N 1 S
    (fun i j h => False.elim (h (Subsingleton.elim i j))) O hO
    (fun i => Subsingleton.elim i 0 ▸ hSO)

end AttackT1
