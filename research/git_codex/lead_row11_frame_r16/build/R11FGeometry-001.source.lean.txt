import H456Gate
import StandardIntersection

noncomputable section

namespace Poincare4D.R11F

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition FiniteBranchingPlumbingTower Consumers
open Section10Skeleton H2R5Port
open ReferenceWhitneyIsotopy

abbrev Standard := Fin 4 → ℝ
abbrev modelD : Set Standard := whitneyA 4 2
abbrev modelA : Set Standard := whitneyB 4 2

/-- The reference upper half-disk in the Whitney move coordinates. -/
def referenceDisk : Set Standard :=
  {y | coordN y 0 ^ 2 + coordN y 1 ^ 2 ≤ 1 ∧ 0 ≤ coordN y 1 ∧
    coordN y 2 = 0 ∧ coordN y 3 = 0}

abbrev rootR (Q : LevelTree) : ℝ := FiniteKinkPorts.outerRadius (rootKinks Q)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
    {R : OriginalRealization U} {S₀ S₁ : Set (W U)} {Q : LevelTree}

/-- The open normal product in H4 is used at its returned, compact domain. -/
def zeroNormal (r : ℝ) (hr : 0 ≤ r) : closedBall (0 : ℂ) r :=
  ⟨0, by simpa using hr⟩

def returnedCore {ρ : ThreadingRequestR3 R S₀ S₁ Q} (c : ReturnedChartR3 ρ) :
    C(closedBall (0 : ℂ) (rootR Q), S₁) :=
  c.returned.chart.comp ⟨fun z => (z, zeroNormal ρ.radius ρ.radius_ok.1.le),
    continuous_id.prodMk continuous_const⟩

theorem returnedCore_embedding {ρ : ThreadingRequestR3 R S₀ S₁ Q} (c : ReturnedChartR3 ρ) :
    IsClosedEmbedding (returnedCore c) := by
  apply (returnedCore c).continuous.isClosedEmbedding
  intro x y hxy
  exact congrArg Prod.fst (c.returned.embedding.injective hxy)

/-- On the full outer collar (with the compact range of normal coordinates), H4
retains the original target frame, including the normal coordinate. -/
theorem returned_full_mark {ρ : ThreadingRequestR3 R S₀ S₁ Q} (c : ReturnedChartR3 ρ)
    (z : ThreadingContract.CompactHandle Q ρ.radius)
    (hz : ρ.targetFrame.framed.cut < ‖(z.1 : ℂ)‖) :
    c.returned.chart z =
      ρ.targetFrame.framed.frame ⟨ThreadingContract.compactInOpen Q ρ.radius ρ.radius_ok.2 z, hz⟩ :=
  c.returned.exact_return_frame z hz

/-- The same shadow parametrization as the paired attachment, along with the
physical endpoints of its two sheet arcs. The fields are copied from H3. -/
structure AttachmentRead (S : Type) [TopologicalSpace S] (Q : LevelTree) where
  root : C(unitInterval, CoreCassonTarget.OpenAttachingRegion Q)
  loop : C(unitInterval, S)
  shadow : C(unitInterval × unitInterval, S)

def shadowRadius {S : Type} [TopologicalSpace S] (a : AttachmentRead S Q)
    (b : ℝ) (s t : unitInterval) : ℂ :=
  (1 + (s.val * (b / rootR Q - 1) : ℝ) : ℂ) * ((a.root t).1 : ℂ)

/-- An adapted chart reads the actual two sheets as the ordered reference
sheets. The physical endpoints are prescribed, with their orientation order. -/
structure AdaptedPair (S : Type) [TopologicalSpace S] (D A : Set S) (p q : S) where
  chart : OpenPartialHomeomorph Standard S
  η : ℝ
  eta_pos : 0 < η
  room : whitneyDom 4 η ⊆ chart.source
  d_read : ∀ y ∈ chart.source, chart y ∈ D ↔ y ∈ modelD
  a_read : ∀ y ∈ chart.source, chart y ∈ A ↔ y ∈ modelA
  first : chart (whitneyPt 4 (-1)) = p
  second : chart (whitneyPt 4 1) = q

/-- The chart for the topological Whitney trick must exhibit the returned
marked handle and the actual shadow together, in one coordinate system.
The planar coordinates can change. The two normal coordinates are literal. -/
structure MarkedDisk {ρ : ThreadingRequestR3 R S₀ S₁ Q} (c : ReturnedChartR3 ρ)
    (a : AttachmentRead S₁ Q) (D A allSheets : Set S₁) (p q : S₁) where
  adapted : AdaptedPair S₁ D A p q
  outer : ℝ
  outer_gt : rootR Q < outer
  param : OpenPartialHomeomorph (ℂ × ℂ) Standard
  domain : closedBall (0 : ℂ) outer ×ˢ closedBall (0 : ℂ) ρ.radius ⊆ param.source
  in_room : MapsTo param (closedBall (0 : ℂ) outer ×ˢ closedBall (0 : ℂ) ρ.radius)
    (whitneyDom 4 adapted.η)
  normal_read : ∀ (z w : ℂ), (z,w) ∈ closedBall (0 : ℂ) outer ×ˢ closedBall (0 : ℂ) ρ.radius →
    coordN (param (z,w)) 2 = w.re ∧ coordN (param (z,w)) 3 = w.im
  model_disk : (fun z : ℂ => param (z,0)) '' closedBall (0 : ℂ) outer = referenceDisk
  handle_read : ∀ z : ThreadingContract.CompactHandle Q ρ.radius,
    adapted.chart (param (z.1.val,z.2.val)) = c.returned.chart z
  shadow_read : ∀ s t : unitInterval,
    adapted.chart (param (shadowRadius a outer s t,0)) = a.shadow (s,t)
  loop_read : ∀ t : unitInterval,
    adapted.chart (param (shadowRadius a outer 1 t,0)) = a.loop t
  boundary_read :
    (fun z : ℂ => adapted.chart (param (z,0))) '' sphere (0 : ℂ) outer = range a.loop
  sheets_read :
    (fun z : ℂ => adapted.chart (param (z,0))) '' closedBall (0 : ℂ) outer ∩ allSheets =
      range a.loop

/-- The marked disk and its normal product are the same chart, restricted. -/
def MarkedDisk.productMap {ρ : ThreadingRequestR3 R S₀ S₁ Q} {c : ReturnedChartR3 ρ}
    {a : AttachmentRead S₁ Q} {D A allSheets : Set S₁} {p q : S₁}
    (d : MarkedDisk c a D A allSheets p q)
    (z : closedBall (0 : ℂ) d.outer × closedBall (0 : ℂ) ρ.radius) : S₁ :=
  d.adapted.chart (d.param (z.1.val,z.2.val))

theorem MarkedDisk.product_embedding
    {ρ : ThreadingRequestR3 R S₀ S₁ Q} {c : ReturnedChartR3 ρ}
    {a : AttachmentRead S₁ Q} {D A allSheets : Set S₁} {p q : S₁}
    (d : MarkedDisk c a D A allSheets p q) : IsClosedEmbedding d.productMap := by
  let f : closedBall (0 : ℂ) d.outer × closedBall (0 : ℂ) ρ.radius → ℂ × ℂ :=
    fun z => (z.1.val,z.2.val)
  have hf : Continuous f :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hmem (z : closedBall (0 : ℂ) d.outer × closedBall (0 : ℂ) ρ.radius) :
      f z ∈ closedBall (0 : ℂ) d.outer ×ˢ closedBall (0 : ℂ) ρ.radius :=
    ⟨z.1.property,z.2.property⟩
  have hc : Continuous (d.param ∘ f) :=
    d.param.continuousOn.comp_continuous hf (fun z => d.domain (hmem z))
  apply (d.adapted.chart.continuousOn.comp_continuous hc
    (fun z => d.adapted.room (d.in_room (hmem z)))).isClosedEmbedding
  intro x y h
  have hxy := d.param.injOn (d.domain (hmem x)) (d.domain (hmem y))
    (d.adapted.chart.injOn (d.adapted.room (d.in_room (hmem x)))
      (d.adapted.room (d.in_room (hmem y))) h)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hxy)) (Subtype.ext (congrArg Prod.snd hxy))

theorem MarkedDisk.disk_embedding
    {ρ : ThreadingRequestR3 R S₀ S₁ Q} {c : ReturnedChartR3 ρ}
    {a : AttachmentRead S₁ Q} {D A allSheets : Set S₁} {p q : S₁}
    (d : MarkedDisk c a D A allSheets p q) :
    IsClosedEmbedding (fun z : closedBall (0 : ℂ) d.outer => d.productMap (z, zeroNormal _ ρ.radius_ok.1.le)) := by
  apply (d.product_embedding.continuous.comp (continuous_id.prodMk continuous_const)).isClosedEmbedding
  intro x y h
  exact congrArg Prod.fst (d.product_embedding.injective h)

end Poincare4D.R11F
