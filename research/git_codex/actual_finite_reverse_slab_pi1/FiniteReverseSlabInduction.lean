import RegularSuperlevelConnectivity

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.ActualFiniteReverseSlabPi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open OriginalCountableMorseDecomposition ActualNativeStageInclusionPi1 ActualFiniteHighSlabPi1

variable {P:Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U:Opens P}

/-- EXPLICIT intermediate dependency. This is NOT a producer: the final
original-R theorem must supply it from the actual reverse singleton proof. -/
def LocalReverseCrossingInput (R:OriginalRealization U):Prop:=
  ∀q,IsCriticalPointAt nativeModel R.function q→
    morseIndex nativeModel R.function q≤2→∀a b:ℝ,R.function q∈Ioo a b→
    ∃ℓ r:ℝ,∃hℓr:ℓ<r,a<ℓ ∧ ℓ<R.function q ∧ R.function q<r ∧ r<b ∧
      (∀x,R.function x∈Icc ℓ r→IsCriticalPointAt nativeModel R.function x→x=q) ∧
      RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) ℓ ∧
      RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) r ∧
      ∀_hPC:PathConnectedSpace (SublevelSpace (fun x=>-R.function x) (-r)),
        PathConnectedSpace (SublevelSpace (fun x=>-R.function x) (-ℓ)) ∧
        ∀x:SublevelSpace (fun y=>-R.function y) (-r),
          Bijective (FundamentalGroup.map
            (sublevelInclusion (g:=fun y=>-R.function y) (neg_le_neg hℓr.le)) x)

/-- Real strong induction counts ORIGINAL g critical points. Reverse order
is right band -> singleton -> left band; every map remains literal inclusion.
The localCrossing parameter is honestly explicit in this intermediate. -/
theorem finite_reverse_slab_of_local_crossings (R:OriginalRealization U)
    (localCrossing:LocalReverseCrossingInput R) (N:ℕ) :
    ∀a b:ℝ,(criticalSlab R a b).ncard=N→∀hab:a<b,
      RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) a→
      RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) b→
      (∀x:P,R.bottom_function x∈Icc a b→
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.bottom_function x)→
      (∀x:U,R.top_function x∈Icc a b→
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.top_function x)→
      (∀x,R.function x∈Ioo a b→IsCriticalPointAt nativeModel R.function x→
        morseIndex nativeModel R.function x≤2)→
      ∀_hPC:PathConnectedSpace (SublevelSpace (fun x=>-R.function x) (-b)),
        PathConnectedSpace (SublevelSpace (fun x=>-R.function x) (-a)) ∧
        ∀x:SublevelSpace (fun y=>-R.function y) (-b),
          Bijective (FundamentalGroup.map
            (sublevelInclusion (g:=fun y=>-R.function y) (neg_le_neg hab.le)) x) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a b hN hab ha hb hB hT hk hPC
    let _:=hPC
    by_cases hz:criticalSlab R a b=∅
    · apply actual_regular_superlevel_connected_inclusion_pi1 R.data hab _ hB hT
      intro x hx hc
      have hxa:a<R.function x:=lt_of_le_of_ne hx.1 (fun he=>ha.1 x he.symm hc)
      have hxb:R.function x<b:=lt_of_le_of_ne hx.2 (fun he=>hb.1 x he hc)
      have hm:x∈criticalSlab R a b:=⟨⟨hxa,hxb⟩,hc⟩
      rw [hz] at hm
      exact hm.elim
    · obtain ⟨q,hq⟩:=Set.nonempty_iff_ne_empty.mpr hz
      obtain ⟨ℓ,r,hℓr,haℓ,hℓq,hqr,hrb,_honly,hℓreg,hrreg,hcross⟩:=
        localCrossing q hq.2 (hk q hq.1 hq.2) a b hq.1
      have hleft:criticalSlab R a ℓ⊂criticalSlab R a b:=by
        refine ⟨?_,?_⟩
        · intro x hx
          exact ⟨⟨hx.1.1,hx.1.2.trans (hℓr.trans hrb)⟩,hx.2⟩
        · intro hback
          have hqleft:=hback hq
          exact (not_lt_of_ge hℓq.le) hqleft.1.2
      have hright:criticalSlab R r b⊂criticalSlab R a b:=by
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
      obtain ⟨hPCr,hmapright⟩:=ih _ hnright r b rfl hrb hrreg hb
        (fun x hx=>hB x (hrightcc hx)) (fun x hx=>hT x (hrightcc hx))
        (fun x hx hc=>hk x ⟨(haℓ.trans hℓr).trans hx.1,hx.2⟩ hc) hPC
      let _:=hPCr
      obtain ⟨hPCℓ,hmapcross⟩:=hcross hPCr
      let _:=hPCℓ
      obtain ⟨hPCa,hmapleft⟩:=ih _ hnleft a ℓ rfl haℓ ha hℓreg
        (fun x hx=>hB x (hleftcc hx)) (fun x hx=>hT x (hleftcc hx))
        (fun x hx hc=>hk x ⟨hx.1,hx.2.trans (hℓr.trans hrb)⟩ hc) hPCℓ
      refine ⟨hPCa,?_⟩
      exact sublevel_inclusion_pi1_trans
        (neg_le_neg ((hℓr.trans hrb).le)) (neg_le_neg haℓ.le)
        (sublevel_inclusion_pi1_trans (neg_le_neg hrb.le) (neg_le_neg hℓr.le)
          hmapright hmapcross) hmapleft

end Poincare4D.ActualFiniteReverseSlabPi1
