import I5XCircleControl
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped ContinuousMap
namespace Poincare4D.H1.Handle.I5X

open I3Middle (ConvexWindow)
variable {M Z : Type} [TopologicalSpace M] [MetricSpace Z] {L : C(Z,M)} {G : Set M}

theorem finset_circle_control {J : Set Z} (W : J → TimedWindow L G) (s : Finset J) :
    ∃ Q : CircleSourceControl L G, ∀ z ∈ Q.domain,
      (∃ j ∈ s, (W j).weight z.1 = 1) → Q.read (1,z) = z.2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨initialControl L G,by simp⟩
  | insert j s _ ih =>
    obtain ⟨Q,hQ⟩ := ih
    refine ⟨extendControl Q (W j),?_⟩
    rintro z hz ⟨k,hk,hw⟩
    rcases Finset.mem_insert.mp hk with rfl | hprev
    · exact extendControl_finishes Q _ hz hw
    · exact extendControl_keeps Q (W j) hz (hQ z hz.1 ⟨k,hprev,hw⟩)

/-- Every sufficiently close map has a continuous homotopy using the
same finite chart windows and taking values in the prescribed open region. -/
theorem compact_source_homotopy_control [CompactSpace Z] [T2Space M]
    (hL : ∀ t, L t ∈ G)
    (hlocal : ∀ t, ∃ W : ConvexWindow M G, L t ∈ W.region) :
    ∃ A : Set (M × M), IsOpen A ∧ (∀ x, (x,x) ∈ A) ∧
      ∀ f : C(Z,M), (∀ t, (L t,f t) ∈ A) →
        ∃ H : L.Homotopy f, ∀ z, H z ∈ G := by
  obtain ⟨W,s,hW⟩ := finite_timed_windows L isCompact_univ fun t _ => hlocal t
  obtain ⟨Q,hQ⟩ := finset_circle_control W s
  let E := {p : Z × (M × M) | L p.1 = p.2.1} ∩
    (fun p : Z × (M × M) => (p.1,p.2.2)) ⁻¹' Q.domainᶜ
  have hcE : IsClosed E :=
    (isClosed_eq (L.continuous.comp continuous_fst) continuous_snd.fst).inter
      (Q.open_domain.isClosed_compl.preimage (continuous_fst.prodMk continuous_snd.snd))
  let A := (Prod.snd '' E)ᶜ
  have hA : IsOpen A := (isClosedMap_snd_of_compactSpace _ hcE).isOpen_compl
  have hAd (x : M) : (x,x) ∈ A := by
    rintro ⟨⟨z,⟨y₁,y₂⟩⟩,⟨he,hn⟩,hp⟩
    have h₁ := congrArg Prod.fst hp
    have h₂ := congrArg Prod.snd hp
    change L z = y₁ at he
    change (z,y₂) ∉ Q.domain at hn
    change y₁ = x at h₁
    change y₂ = x at h₂
    exact hn (show (z,y₂) ∈ Q.domain from (he.trans (h₁.trans h₂.symm)) ▸ Q.graph_mem z)
  refine ⟨A,hA,hAd,?_⟩
  intro f hf
  have hdom (z : Z) : (z,f z) ∈ Q.domain := by
    by_contra hz
    exact hf z ⟨(z,(L z,f z)),⟨rfl,hz⟩,rfl⟩
  let j (z : unitInterval × Z) := (z.1,(z.2,f z.2))
  have hj : Continuous j :=
    continuous_fst.prodMk (continuous_snd.prodMk (f.continuous.comp continuous_snd))
  refine ⟨{
    toFun := Q.read ∘ j
    continuous_toFun := Q.continuous_read.comp_continuous hj (fun z => hdom z.2)
    map_zero_left := fun z => Q.zero _ (hdom z)
    map_one_left := fun z => hQ _ (hdom z) (hW z (mem_univ _)) },?_⟩
  exact fun z => Q.read_mem z.1 _ (hdom z.2) (hL z.2)

end Poincare4D.H1.Handle.I5X
