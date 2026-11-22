import H3XStatementsR5
import H345HuntChecksR3

/-! A trapped marked plus point can fail already at H3a. This check uses
DirectFlowR3 and KIsSurgery, before the H5 belt condition. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5PortBridge H3

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {F : FlowExportR3 B} {T : RawMiddle B.core}

structure CompleteRegularOrbit (F : FlowExportR3 B) (p : W U) : Prop where
  noncritical : p ∉ criticalSet B
  domain : ∀ t : ℝ, (t,p) ∈ F.flow.domain
  shifted : ∀ t s : ℝ, (s,F.flow.map t p) ∈ F.flow.domain

theorem CompleteRegularOrbit.height_strictMono {p : W U} (H : CompleteRegularOrbit F p) :
    StrictMono (fun t : ℝ => F.flow.height (F.flow.map t p)) := by
  intro t u htu
  have hnc : F.flow.map t p ∉ criticalSet B := by
    intro hcrit
    have he := F.flow.add (-t) t p (H.domain t) (H.shifted t (-t)) (by simpa using H.domain 0)
    rw [neg_add_cancel, F.flow.zero p (H.domain 0), F.critical_fixed _ hcrit _ (H.shifted t (-t))] at he
    exact H.noncritical (he ▸ hcrit)
  have he := F.flow.add (u-t) t p (H.domain t) (H.shifted t (u-t))
    (by simpa only [sub_add_cancel] using H.domain u)
  rw [sub_add_cancel] at he
  change F.flow.height (F.flow.map t p) < F.flow.height (F.flow.map u p)
  rw [he]
  exact F.strict _ _ (H.shifted t (u-t)) (sub_pos.mpr htu) hnc

theorem no_finite_target_of_trapped_orbit {p w : W U} {S : Set (W U)}
    (H : CompleteRegularOrbit F p)
    (hlim : Tendsto (fun t : ℝ => F.flow.map t p) atTop (nhds w))
    (hcont : ContinuousAt F.flow.height w)
    (hle : ∀ y ∈ S, F.flow.height w ≤ F.flow.height y) :
    ∀ t : ℝ, F.flow.map t p ∉ S := by
  intro t ht
  have hm := H.height_strictMono
  have htend : Tendsto (fun t : ℝ => F.flow.height (F.flow.map t p)) atTop
    (nhds (F.flow.height w)) := hcont.tendsto.comp hlim
  have hb := ge_of_tendsto htend
    (eventually_atTop.mpr ⟨t+1, fun u hu => hm.monotone hu⟩)
  have hl := hm (show t < t+1 by linarith)
  exact (not_lt_of_ge (hle _ ht)) (hl.trans_le hb)

theorem no_selected_provenance_of_trapped_kept_a (a : H3aCertificateR3 T)
    (i : ℕ) (j : Fin (B.core.raw.Bhandles i).two) (s : CompactTriadInterface.Sphere2)
    (hoff : ((a.bsys i).a j s).val ∉ (a.bsys i).dTubes)
    (w : W U)
    (H : CompleteRegularOrbit F ((a.bsys i).a j s).val)
    (hlim : Tendsto (fun t : ℝ => F.flow.map t ((a.bsys i).a j s).val) atTop (nhds w))
    (hcont : ContinuousAt F.flow.height w)
    (hle : ∀ y ∈ T.M1 i, F.flow.height w ≤ F.flow.height y) :
    ¬ G0middleR3 F.flow T a := by
  intro ha
  let x : (a.ksrc i).plusCore := ⟨_, (ha.1 i).plus_keeps_a j s hoff⟩
  obtain ⟨D⟩ := ha.2.2.2.1 i
  have hm : F.flow.map (D.plus.time x) x.val ∈ T.M1 i :=
    D.plus.arrive x ▸ ((T.Xsystem i).pushPlus ((a.ksrc i).plusIso x)).property
  exact no_finite_target_of_trapped_orbit H hlim hcont hle (D.plus.time x) hm

#print axioms CompleteRegularOrbit.height_strictMono
#print axioms no_selected_provenance_of_trapped_kept_a
end Poincare4D.H3X
