import B2CIntrinsicProjectedRoomR3b
import B2CIntrinsicOrderingR3b

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap
open B2CIntrinsicFlowR3b

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z} {A : AdmissibleInputR3 D} {S : AdmissibleState A} {p q : W U}
  {J : B2CIntrinsicPairWindowR3b S p q} {G : B2CIntrinsicChartBackgroundR3b J}
  {E : B2CIntrinsicStripR3b G}

/-- The intrinsic general-position output concerns only two compact
Morse cores. Their neighborhoods and separated footprints are derived. -/
structure B2CIntrinsicCoreSeparationR3b (F : B2CIntrinsicFlowR3b E) where
  lower : Set (W U)
  upper : Set (W U)
  lower_compact : IsCompact lower
  upper_compact : IsCompact upper
  lower_mem : p ∈ lower
  upper_mem : q ∈ upper
  cover : normalSmallBalls G.chart ⊆ lower ∪ upper
  upper_room : upper ⊆ intrinsicOrderingRoomR3b D ∩ S.val.f ⁻¹' Icc J.a J.b
  distinct_orbits : ∀ x ∈ lower, ∀ t, F.flow t x ∉ upper

theorem separation_of_intrinsic_coresR3b [SigmaCompactSpace (W U)]
    {F : B2CIntrinsicFlowR3b E} (H : B2CIntrinsicCoreSeparationR3b F)
    (hlt : S.val.f p < S.val.f q) :
    Nonempty (B2CIntrinsicSeparationR3b F) := by
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) :=
    nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  let : NormalSpace (W U) := inferInstance
  let c := (S.val.f p + S.val.f q) / 2
  have hc : c ∈ Ioo (S.val.f p) (S.val.f q) :=
    ⟨by dsimp [c]; linarith [hlt],by dsimp [c]; linarith [hlt]⟩
  have hcb : c ∈ Icc J.a J.b := ⟨J.p_in.1.le.trans hc.1.le,hc.2.le.trans J.q_in.2.le⟩
  let π := F.projection c
  have hπ : Continuous π := (F.projection_smooth c).continuous
  let X := intrinsicOrderingRoomR3b D
  let K₀ := (π '' H.lower) ∪ Xᶜ
  let K₁ := π '' H.upper
  have hK₀ : IsClosed K₀ :=
    (H.lower_compact.image hπ).isClosed.union intrinsicOrderingRoom_openR3b.isClosed_compl
  have hK₁ : IsClosed K₁ := (H.upper_compact.image hπ).isClosed
  have hDis : Disjoint K₀ K₁ := by
    apply Set.disjoint_left.mpr
    rintro z (⟨x,hx,hxz⟩ | hz) ⟨y,hy,hyz⟩
    · obtain ⟨t,ht⟩ := F.projection_eq_implies_common_orbitR3b (hxz.trans hyz.symm)
      exact H.distinct_orbits x hx t (ht.symm ▸ hy)
    · rw [← hyz] at hz
      exact hz ((F.projection_room_iffR3b hcb (H.upper_room hy).2).mpr (H.upper_room hy).1)
  obtain ⟨O₀,hO₀,hsub₀,hcl₀⟩ := normal_exists_closure_subset hK₀ hK₁.isOpen_compl
    (fun _ hx hy => Set.disjoint_left.mp hDis hx hy)
  obtain ⟨O₁,hO₁,hsub₁,hcl₁⟩ := normal_exists_closure_subset hK₁ isClosed_closure.isOpen_compl
    (fun _ hx hy => hcl₀ hy hx)
  let regular : Opens (W U) :=
    ⟨S.val.f ⁻¹' Ioo J.a J.b ∩ (interior Z.carrier \ (H.lower ∪ H.upper)),
      (isOpen_Ioo.preimage S.val.smooth.continuous).inter
        (isOpen_interior.sdiff (H.lower_compact.union H.upper_compact).isClosed)⟩
  have hExcluded (x : W U) (hx : S.val.f x ∈ Ioo J.a J.b) (h : x ∉ X) :
      π x ∈ O₀ :=
    hsub₀ (Or.inr (fun h' => h ((F.projection_room_iffR3b hcb (Ioo_subset_Icc_self hx)).mp h')))
  refine ⟨{ c := c, c_mid := hc
            regular := regular
            zeroZone := ⟨π ⁻¹' O₀,hO₀.preimage hπ⟩
            oneZone := ⟨π ⁻¹' O₁,hO₁.preimage hπ⟩
            separate_zones := ?_
            cover := ?_
            regular_unit := ?_
            lower_in_zero := hsub₀ (Or.inl (mem_image_of_mem π H.lower_mem))
            upper_in_one := hsub₁ (mem_image_of_mem π H.upper_mem)
            excluded_in_zero := ?_
            zeroFoot := closure O₀
            oneFoot := closure O₁
            zero_closed := isClosed_closure
            one_closed := isClosed_closure
            separate_feet := Set.disjoint_left.mpr (fun _ hx hy => hcl₁ hy hx)
            read_zero := fun _ hx => subset_closure hx.2
            read_one := fun _ hx => subset_closure hx.2 }⟩
  · exact Set.disjoint_left.mpr (fun _ hx hy => hcl₁ (subset_closure hy) (subset_closure hx))
  · intro x hx
    by_cases hX : x ∈ X
    · by_cases h : x ∈ H.lower ∪ H.upper
      · exact h.elim (fun h₀ => Or.inl (Or.inl (hsub₀ (Or.inl (mem_image_of_mem π h₀)))))
          (fun h₁ => Or.inl (Or.inr (hsub₁ (mem_image_of_mem π h₁))))
      · exact Or.inr ⟨hx,hX.1.1,h⟩
    · exact Or.inl (Or.inl (hExcluded x hx hX))
  · intro x hx
    exact ⟨⟨interior_subset hx.2.1,Ioo_subset_Icc_self hx.1⟩, fun h => hx.2.2 (H.cover h)⟩
  · intro x h hx
    exact hExcluded x hx (fun hX => h.elim (fun h' => h' hX.1) (fun h' => h' hX.2))

def B2CIntrinsicCoreSeparationSupplyR3b (A : AdmissibleInputR3 D) : Prop :=
  ∀ (S : AdmissibleState A), InjOn S.val.f (Crit S.val) →
    ∀ p q, (p,q) ∈ B2CInversions S.val →
      (∀ x ∈ Crit S.val, S.val.f x ∉ Ioo (S.val.f p) (S.val.f q)) →
      ∀ J : B2CIntrinsicPairWindowR3b S p q, Nonempty (B2CIntrinsicChartBackgroundR3b J) →
      ∃ (G : B2CIntrinsicChartBackgroundR3b J) (E : B2CIntrinsicStripR3b G)
        (F : B2CIntrinsicFlowR3b E), Nonempty (B2CIntrinsicCoreSeparationR3b F)

theorem intrinsic_separation_of_no_core_orbitR3b [SigmaCompactSpace (W U)]
    (supply : B2CIntrinsicCoreSeparationSupplyR3b A) : B2CIntrinsicSeparationSupplyR3b A := by
  intro S hinj p q hpq hadj J hBg
  obtain ⟨G,E,F,⟨H⟩⟩ := supply S hinj p q hpq hadj J hBg
  exact ⟨G,E,F,separation_of_intrinsic_coresR3b H hpq.2.2.1⟩

end Poincare4D.B2S.StandaloneR3b
