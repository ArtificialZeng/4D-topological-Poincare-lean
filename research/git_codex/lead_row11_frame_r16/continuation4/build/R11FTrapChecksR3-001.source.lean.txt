import R11FActualR3

noncomputable section

namespace Poincare4D.R11F.R3

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap Topology
open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5PortBridge H3 H456

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {F : FlowExportR3 B}

structure FullRegularOrbit (F : FlowExportR3 B) (p : W U) : Prop where
  noncritical : p ∉ criticalSet B
  domain : ∀ t : ℝ, (t,p) ∈ F.flow.domain
  translated : ∀ t r : ℝ, (r,F.flow.map t p) ∈ F.flow.domain

theorem FullRegularOrbit.strictHeight {p : W U} (h : FullRegularOrbit F p) :
    StrictMono (fun t : ℝ => F.flow.height (F.flow.map t p)) := by
  have hnc (t : ℝ) : F.flow.map t p ∉ criticalSet B := by
    intro hcrit
    have hs := F.flow.add (-t) t p (h.domain t) (h.translated t (-t)) (h.domain (-t+t))
    rw [neg_add_cancel,F.flow.zero p (h.domain 0),F.critical_fixed _ hcrit _ (h.translated t (-t))] at hs
    exact h.noncritical (hs ▸ hcrit)
  intro a b hab
  have he : F.flow.map b p = F.flow.map (b-a) (F.flow.map a p) := by
    simpa using F.flow.add (b-a) a p (h.domain a) (h.translated a (b-a)) (h.domain (b-a+a))
  change F.flow.height (F.flow.map a p) < F.flow.height (F.flow.map b p)
  rw [he]
  exact F.strict _ _ (h.translated a (b-a)) (sub_pos.mpr hab) (hnc a)

structure ForwardTrap (F : FlowExportR3 B) (S : Set (W U)) (p w : W U) : Prop where
  regular : FullRegularOrbit F p
  limit : Tendsto (fun t : ℝ => F.flow.map t p) atTop (nhds w)
  continuous_height : ContinuousAt F.flow.height w
  separates : ∀ x ∈ S, F.flow.height w ≤ F.flow.height x

structure BackwardTrap (F : FlowExportR3 B) (S : Set (W U)) (p w : W U) : Prop where
  regular : FullRegularOrbit F p
  limit : Tendsto (fun t : ℝ => F.flow.map t p) atBot (nhds w)
  continuous_height : ContinuousAt F.flow.height w
  separates : ∀ x ∈ S, F.flow.height x ≤ F.flow.height w

theorem ForwardTrap.no_section {S : Set (W U)} {p w : W U} (h : ForwardTrap F S p w) :
    ∀ t : ℝ, F.flow.map t p ∉ S := by
  intro t ht
  have hs := h.regular.strictHeight
  have hlt := hs (show t < t+1 by linarith)
  have hb : F.flow.height (F.flow.map (t+1) p) ≤ F.flow.height w := ge_of_tendsto (h.continuous_height.tendsto.comp h.limit)
    (eventually_atTop.mpr ⟨t+1,fun _ hle => hs.monotone hle⟩)
  exact (not_lt_of_ge (hb.trans (h.separates _ ht))) hlt

theorem BackwardTrap.no_section {S : Set (W U)} {p w : W U} (h : BackwardTrap F S p w) :
    ∀ t : ℝ, F.flow.map t p ∉ S := by
  intro t ht
  have hs := h.regular.strictHeight
  have hlt := hs (show t-1 < t by linarith)
  have hb : F.flow.height w ≤ F.flow.height (F.flow.map (t-1) p) := le_of_tendsto (h.continuous_height.tendsto.comp h.limit)
    (eventually_atBot.mpr ⟨t-1,fun _ hle => hs.monotone hle⟩)
  exact (not_lt_of_ge ((h.separates _ ht).trans hb)) hlt

section Actual
variable {Q : JointExportR4 B} (Pk : PackageR4 B Q) (Ho : H4OutputR4 Pk)

abbrev selectedPlusStart (b : BSideR4 Pk.toR3 Ho)
    (i : ℕ) (c : ConnectedComponents (Pk.toR3.T.K.plus i)) (s : Sphere2) :=
  plusSource (selectedR3World Pk Ho) b i c s

/-- The hit follows before belt embedding and final pairing are requested. -/
theorem selected_plus_hits_from_clearing (b : BSideR4 Pk.toR3 Ho)
    (i : ℕ) (c : ConnectedComponents (Pk.toR3.T.K.plus i))
    (v : PlusExitBand (selectedR3World Pk Ho) b i c) (s : Sphere2) :
    ∃ t, Q.flowExport.flow.map t (selectedPlusStart Pk Ho b i c s) ∈ Pk.toR3.T.M2 i := by
  let clear := plusSource_clear (selectedR3World Pk Ho) b i c
  let T := v.band.exit_transport clear
  refine ⟨T.time s,?_⟩
  change (selectedR3World Pk Ho).flow.map (T.time s) (plusSource (selectedR3World Pk Ho) b i c s) ∈
    (selectedR3World Pk Ho).level i
  rw [← T.arrive s]
  exact v.band.exit_level clear s

theorem no_forward_trapped_plus_R3 (b : BSideR4 Pk.toR3 Ho)
    (i : ℕ) (c : ConnectedComponents (Pk.toR3.T.K.plus i))
    (v : PlusExitBand (selectedR3World Pk Ho) b i c) (s : Sphere2) (w : W U) :
    ¬ ForwardTrap Q.flowExport (Pk.toR3.T.M2 i) (selectedPlusStart Pk Ho b i c s) w := by
  intro h
  obtain ⟨t,ht⟩ := selected_plus_hits_from_clearing Pk Ho b i c v s
  exact h.no_section t ht

theorem no_backward_trapped_plus_R3 (b : BSideR4 Pk.toR3 Ho)
    (i : ℕ) (c : ConnectedComponents (Pk.toR3.T.K.plus i))
    (v : PlusExitBand (selectedR3World Pk Ho) b i c) (s : Sphere2) (w : W U) :
    ¬ BackwardTrap Q.flowExport (Pk.toR3.T.M2 i) (selectedPlusStart Pk Ho b i c s) w := by
  intro h
  obtain ⟨t,ht⟩ := selected_plus_hits_from_clearing Pk Ho b i c v s
  exact h.no_section t ht

theorem no_odd_connecting_trapped_plus_R3 (b : BSideR4 Pk.toR3 Ho)
    (i : ℕ) (c : ConnectedComponents (Pk.toR3.T.K.plus i))
    (v : PlusExitBand (selectedR3World Pk Ho) b i c) (s : Sphere2)
    (k : Fin (B.core.raw.Bhandles i).three)
    (translated : ∀ t r : ℝ,
      (r,Q.flowExport.flow.map t (selectedPlusStart Pk Ho b i c s)) ∈ Q.flowExport.flow.domain)
    (continuous_height : ContinuousAt Q.flowExport.flow.height (handleCenterR4 B (hB3 B.core i k)))
    (separates : ∀ y ∈ Pk.toR3.T.M2 i, Q.flowExport.flow.height (handleCenterR4 B (hB3 B.core i k)) ≤
      Q.flowExport.flow.height y) :
    ¬ ConnectingR4 B Q.flowExport (hB3 B.core i k) (hB2 B.core i ((Pk.toR3.a.ksrc i).plusIndex c))
      (selectedPlusStart Pk Ho b i c s) := by
  intro h
  exact no_forward_trapped_plus_R3 Pk Ho b i c v s _
    ⟨⟨h.2.2.1,h.2.2.2.1,translated⟩,h.2.2.2.2.1,continuous_height,separates⟩

end Actual
end Poincare4D.R11F.R3
