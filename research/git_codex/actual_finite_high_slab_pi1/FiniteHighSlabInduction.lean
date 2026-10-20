import SameOriginalHighCrossing

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap
namespace Poincare4D.ActualFiniteHighSlabPi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open OriginalCountableMorseDecomposition ActualNativeStageInclusionPi1
variable {P:Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U:Opens P}

/-- Actual native critical points in the original open height slab. -/
def criticalSlab (R:OriginalRealization U) (a b:ℝ):Set (CappedCylinder (U:Set P)):=
  {x|R.function x∈Ioo a b∧IsCriticalPointAt nativeModel R.function x}

/-- Properness and the proved local discreteness imply genuine finite
critical data on the actual compact slab, not a supplied crossing list. -/
theorem criticalSlab_finite (R:OriginalRealization U) (a b:ℝ):
    (criticalSlab R a b).Finite :=
  (R.data.finite (R.function ⁻¹' Icc a b)
    (R.data.proper.isCompact_preimage isCompact_Icc)).subset
      (fun _ hx=>⟨Ioo_subset_Icc_self hx.1,hx.2⟩)

/-- Strong cardinal induction splits at a GENUINELY PRODUCED native high
crossing. Both remaining bands have strictly fewer original critical points.
Every composed pi1 map is the literal original natural inclusion. -/
theorem actual_finite_high_slab_of_critical_count (R:OriginalRealization U)
    (hinj:InjOn R.function {x|IsCriticalPointAt nativeModel R.function x})
    (hphysical:∀x,IsCriticalPointAt nativeModel R.function x→
      (∀y:P,R.bottom_function y=R.function x→
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.bottom_function y)∧
      (∀y:U,R.top_function y=R.function x→
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.top_function y)) (N:ℕ) :
    ∀a b:ℝ,(criticalSlab R a b).ncard=N→∀hab:a<b,
      RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) a→
      RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) b→
      (∀x:P,R.bottom_function x∈Icc a b→
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.bottom_function x)→
      (∀x:U,R.top_function x∈Icc a b→
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.top_function x)→
      (∀x,R.function x∈Ioo a b→IsCriticalPointAt nativeModel R.function x→
        3≤morseIndex nativeModel R.function x)→
      ∀_hPC:PathConnectedSpace (SublevelSpace R.function a),
        PathConnectedSpace (SublevelSpace R.function b) ∧
        ∀x:SublevelSpace R.function a,
          Bijective (FundamentalGroup.map (sublevelInclusion (g:=R.function)
            hab.le) x) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a b hN hab ha hb hB hT hk hPC
    let _:=hPC
    by_cases hz:criticalSlab R a b=∅
    · apply actual_regular_connected_inclusion_pi1 R.data hab _ hB hT
      intro x hx hc
      have hxa:a<R.function x:=lt_of_le_of_ne hx.1 (fun he=>ha.1 x he.symm hc)
      have hxb:R.function x<b:=lt_of_le_of_ne hx.2 (fun he=>hb.1 x he hc)
      have hm:x∈criticalSlab R a b:=⟨⟨hxa,hxb⟩,hc⟩
      rw [hz] at hm
      exact hm.elim
    · obtain ⟨q,hq⟩:=Set.nonempty_iff_ne_empty.mpr hz
      obtain ⟨ℓ,r,hℓr,haℓ,hℓq,hqr,hrb,_honly,hℓreg,hrreg,hcross⟩:=
        exists_same_original_connected_high_crossing R hinj hphysical q hq.2
          (hk q hq.1 hq.2) hq.1
      have hleft:criticalSlab R a ℓ⊂criticalSlab R a b := by
        refine ⟨?_,?_⟩
        · intro x hx
          exact ⟨⟨hx.1.1,hx.1.2.trans (hℓr.trans hrb)⟩,hx.2⟩
        · intro hback
          have hqleft:=hback hq
          exact (not_lt_of_ge hℓq.le) hqleft.1.2
      have hright:criticalSlab R r b⊂criticalSlab R a b := by
        refine ⟨?_,?_⟩
        · intro x hx
          exact ⟨⟨(haℓ.trans hℓr).trans hx.1.1,hx.1.2⟩,hx.2⟩
        · intro hback
          have hqright:=hback hq
          exact (not_lt_of_ge hqr.le) hqright.1.1
      have hnleft:(criticalSlab R a ℓ).ncard<N:=by
        rw [←hN]
        exact Set.ncard_lt_ncard hleft (criticalSlab_finite R a b)
      have hnright:(criticalSlab R r b).ncard<N:=by
        rw [←hN]
        exact Set.ncard_lt_ncard hright (criticalSlab_finite R a b)
      have hleftcc:Icc a ℓ⊆Icc a b:=fun _ hx=>⟨hx.1,hx.2.trans (hℓr.trans hrb).le⟩
      have hrightcc:Icc r b⊆Icc a b:=fun _ hx=>⟨(haℓ.trans hℓr).le.trans hx.1,hx.2⟩
      obtain ⟨hPCℓ,hmapleft⟩:=ih _ hnleft a ℓ rfl haℓ ha hℓreg
        (fun x hx=>hB x (hleftcc hx)) (fun x hx=>hT x (hleftcc hx))
        (fun x hx hc=>hk x ⟨hx.1,hx.2.trans (hℓr.trans hrb)⟩ hc) hPC
      let _:=hPCℓ
      obtain ⟨hPCr,hmapcross⟩:=hcross hPCℓ
      let _:=hPCr
      obtain ⟨hPCb,hmapright⟩:=ih _ hnright r b rfl hrb hrreg hb
        (fun x hx=>hB x (hrightcc hx)) (fun x hx=>hT x (hrightcc hx))
        (fun x hx hc=>hk x ⟨(haℓ.trans hℓr).trans hx.1,hx.2⟩ hc) hPCr
      exact ⟨hPCb,sublevel_inclusion_pi1_trans (haℓ.le.trans hℓr.le) hrb.le
        (sublevel_inclusion_pi1_trans haℓ.le hℓr.le hmapleft hmapcross) hmapright⟩

end Poincare4D.ActualFiniteHighSlabPi1
