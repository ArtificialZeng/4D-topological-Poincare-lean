import B2CIntrinsicCoreSeparationR3b
import B2CAlignedMorseChartR3b

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace Metric
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap
open DifferentialGeometry.Topology.Morse.CellAttachment
open B2CIntrinsicFlowR3b

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z} {A : AdmissibleInputR3 D} {S : AdmissibleState A} {p q : W U}
  {J : B2CIntrinsicPairWindowR3b S p q} {G : B2CIntrinsicChartBackgroundR3b J}
  {E : B2CIntrinsicStripR3b G}

def intrinsicClosedCoreR3b (G : B2CIntrinsicChartBackgroundR3b J) {x : W U} (hx : x ∈ G.crit) :
    Set (W U) := (G.chart x hx).χ '' {y | morseNorm 5 y ≤ (G.chart x hx).r₀}

private theorem core_radius {x : W U} (hx : x ∈ G.crit) :
    (G.chart x hx).r₀ < (G.chart x hx).R' := by
  linarith [(G.chart x hx).hr₀R,(G.chart x hx).hRR',(G.chart x hx).hr₀]

private theorem intrinsicClosedCore_compactR3b {x : W U} (hx : x ∈ G.crit) :
    IsCompact (intrinsicClosedCoreR3b G hx) :=
  (G.chart x hx).isCompact_image_of_subset (isCompact_morseNorm_le _) (core_radius hx)
    (fun _ hy => hy)

private theorem intrinsicClosedCore_memR3b {x : W U} (hx : x ∈ G.crit) :
    x ∈ intrinsicClosedCoreR3b G hx := by
  refine ⟨0,?_,(G.chart x hx).hχ0⟩
  change morseNorm 5 (0 : E5) ≤ (G.chart x hx).r₀
  simpa only [morseNorm,WithLp.toLp_zero,norm_zero] using (G.chart x hx).hr₀.le

private theorem intrinsicClosedCore_roomR3b {x : W U} (hx : x ∈ G.crit) :
    intrinsicClosedCoreR3b G hx ⊆ intrinsicOrderingRoomR3b D ∩ S.val.f ⁻¹' Icc J.a J.b := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := hz
  have hr : ‖y‖ < (G.chart x hx).R' :=
    ((b2c_norm_le_morseNorm y).trans hy).trans_lt (core_radius hx)
  have hb : (G.chart x hx).χ y ∈ (G.chart x hx).χ '' ball 0 (G.chart x hx).R' :=
    mem_image_of_mem _ (by rwa [mem_ball,dist_zero_right])
  have h := G.in_room x hx hb
  exact ⟨⟨h.1,G.interior x hx _ hb⟩,Ioo_subset_Icc_self h.2⟩

/-- The two compact cores are the literal closed small chart balls.
Their only additional geometric requirement is that no orbit visits both. -/
def intrinsicCoreSeparation_of_chart_orbitsR3b (F : B2CIntrinsicFlowR3b E)
    (hp : p ∈ G.crit) (hq : q ∈ G.crit)
    (h : ∀ x ∈ intrinsicClosedCoreR3b G hp, ∀ t,
      F.flow t x ∉ intrinsicClosedCoreR3b G hq) : B2CIntrinsicCoreSeparationR3b F where
  lower := intrinsicClosedCoreR3b G hp
  upper := intrinsicClosedCoreR3b G hq
  lower_compact := intrinsicClosedCore_compactR3b hp
  upper_compact := intrinsicClosedCore_compactR3b hq
  lower_mem := intrinsicClosedCore_memR3b hp
  upper_mem := intrinsicClosedCore_memR3b hq
  cover := by
    intro x hx
    obtain ⟨r,y,hy,hxy⟩ := mem_iUnion.mp hx
    obtain ⟨hr,hf⟩ := (G.critical r.val).mp r.property
    rcases (J.critical_closed r.val hr).mp hf with h' | h'
    · have he : r = ⟨p,hp⟩ := Subtype.ext h'
      rw [he] at hy hxy
      have hlt : morseNorm 5 y < (G.chart p hp).r₀ := hy
      exact Or.inl ⟨y,show morseNorm 5 y ≤ (G.chart p hp).r₀ from hlt.le,hxy⟩
    · have he : r = ⟨q,hq⟩ := Subtype.ext h'
      rw [he] at hy hxy
      have hlt : morseNorm 5 y < (G.chart q hq).r₀ := hy
      exact Or.inr ⟨y,show morseNorm 5 y ≤ (G.chart q hq).r₀ from hlt.le,hxy⟩
  upper_room := intrinsicClosedCore_roomR3b hq
  distinct_orbits := h

/-- The remaining intrinsic general-position producer. All room and
projected-footprint conditions follow from no common orbit of these cores. -/
def B2CIntrinsicNoCoreOrbitSupplyR3b (A : AdmissibleInputR3 D) : Prop :=
  ∀ (S : AdmissibleState A), InjOn S.val.f (Crit S.val) →
    ∀ p q, (p,q) ∈ B2CInversions S.val →
      (∀ x ∈ Crit S.val, S.val.f x ∉ Ioo (S.val.f p) (S.val.f q)) →
      ∀ J : B2CIntrinsicPairWindowR3b S p q, Nonempty (B2CIntrinsicChartBackgroundR3b J) →
      ∃ (G : B2CIntrinsicChartBackgroundR3b J) (E : B2CIntrinsicStripR3b G)
        (F : B2CIntrinsicFlowR3b E) (hp : p ∈ G.crit) (hq : q ∈ G.crit),
        ∀ x ∈ intrinsicClosedCoreR3b G hp, ∀ t, F.flow t x ∉ intrinsicClosedCoreR3b G hq

theorem intrinsic_separation_of_chart_orbit_supplyR3b [SigmaCompactSpace (W U)]
    (supply : B2CIntrinsicNoCoreOrbitSupplyR3b A) : B2CIntrinsicSeparationSupplyR3b A :=
  intrinsic_separation_of_no_core_orbitR3b (fun S hi p q hpq ha J hJ => by
    obtain ⟨G,E,F,hp,hq,h⟩ := supply S hi p q hpq ha J hJ
    exact ⟨G,E,F,⟨intrinsicCoreSeparation_of_chart_orbitsR3b F hp hq h⟩⟩)

end Poincare4D.B2S.StandaloneR3b
