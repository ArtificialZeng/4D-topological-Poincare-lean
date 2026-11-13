import BetaCompactCore
import BetaControlledPaste

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.BetaSphereBridge
universe u v

/-- Fine approximation on an open saturated interior extends over the same
regular collar. Both continuity and closedness are controlled at its seam. -/
theorem splice_relative {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (q : C(X,Y)) (U A : Set X) (hproper : IsProperMap q)
    (hsur : Function.Surjective q) (hU : IsOpen U) (hV : IsOpen (q '' U))
    (hsat : q ⁻¹' (q '' U) = U)
    (hsingle : ∀ x, x ∉ U → ∀ z, q z = q x → z = x)
    (happ : ∀ η : ↥U → ℝ, Continuous η → (∀ x, 0 < η x) →
      ∃ h : ↥U ≃ₜ ↥(q '' U),
        (∀ x : ↥U, dist (q x) (h x : Y) < η x) ∧
        ∀ x : ↥U, (x : X) ∈ A → h x = imageMap q U x) :
    CollarEndpoint.RelativeMajorantApproximation q A := by
  intro η hη hp
  classical
  let ds : X → ℝ := if Uᶜ.Nonempty then fun x => infDist x Uᶜ else fun _ => 1
  let dt : Y → ℝ := if (q '' U)ᶜ.Nonempty then
    fun y => infDist y (q '' U)ᶜ / 2 else fun _ => 1
  have hds : Continuous ds := by
    dsimp [ds]; split_ifs
    · exact continuous_infDist_pt _
    · exact continuous_const
  have hdt : Continuous dt := by
    dsimp [dt]; split_ifs
    · exact (continuous_infDist_pt _).div_const 2
    · exact continuous_const
  let δ : ↥U → ℝ := fun x => min (η x) (min (ds x) (dt (q x)))
  have hd : Continuous δ := (hη.comp continuous_subtype_val).min
    ((hds.comp continuous_subtype_val).min (hdt.comp (q.continuous.comp continuous_subtype_val)))
  have hdp : ∀ x : ↥U, 0 < δ x := by
    intro x
    apply lt_min (hp x)
    apply lt_min
    · dsimp [ds]; split_ifs with hN
      · exact (hU.isClosed_compl.notMem_iff_infDist_pos hN).1 (not_not.mpr x.2)
      · norm_num
    · dsimp [dt]; split_ifs with hN
      · exact half_pos ((hV.isClosed_compl.notMem_iff_infDist_pos hN).1
          (not_not.mpr ⟨x,x.2,rfl⟩))
      · norm_num
  obtain ⟨h,he,hfix⟩ := happ δ hd hdp
  have hsbound : ∀ x : ↥U, ∀ z : X, z ∉ U → dist (q x) (h x : Y) ≤ dist (x : X) z := by
    intro x z hz
    have hle := (le_of_lt (he x)).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hN : Uᶜ.Nonempty := ⟨z,hz⟩
    exact hle.trans (by simpa only [ds,dif_pos hN,if_pos hN] using
      (infDist_le_dist_of_mem (x := (x : X)) hz))
  have htbound : ∀ x : ↥U, ∀ y : Y, y ∉ q '' U →
      dist (q x) (h x : Y) ≤ dist (q x) y / 2 := by
    intro x y hy
    have hle := (le_of_lt (he x)).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hN : (q '' U)ᶜ.Nonempty := ⟨y,hy⟩
    exact hle.trans (by simpa only [dt,dif_pos hN,if_pos hN] using
      (div_le_div_of_nonneg_right (infDist_le_dist_of_mem (x := q x) hy) (by norm_num : (0:ℝ) ≤ 2)))
  let H := pasteAnnulus q U h
  have hc : Continuous H := paste_continuous q q.continuous U hU h hsbound
  have hcl : IsClosedMap H := paste_closed q hproper.isClosedMap U hV hsat h htbound
  have hS : Function.Surjective H := by
    intro y
    by_cases hy : y ∈ q '' U
    · obtain ⟨x,hx⟩ := h.surjective ⟨y,hy⟩
      exact ⟨x,(paste_inside q U h x).trans (congrArg Subtype.val hx)⟩
    · obtain ⟨x,rfl⟩ := hsur y
      exact ⟨x,paste_outside q U h (fun hx => hy ⟨x,hx,rfl⟩)⟩
  have hI : Function.Injective H := by
    intro x z heq
    by_cases hx : x ∈ U
    · have hz : z ∈ U := (paste_preimage q U h hsat z).1 (by
        change H z ∈ q '' U
        rw [← heq]
        exact (paste_preimage q U h hsat x).2 hx)
      have hh : h ⟨x,hx⟩ = h ⟨z,hz⟩ := Subtype.ext (by
        exact (paste_inside q U h ⟨x,hx⟩).symm.trans
          (heq.trans (paste_inside q U h ⟨z,hz⟩)))
      exact congrArg Subtype.val (h.injective hh)
    · have hz : z ∉ U := by
        intro hz
        apply hx
        apply (paste_preimage q U h hsat x).1
        change H x ∈ q '' U
        rw [heq]
        exact (paste_preimage q U h hsat z).2 hz
      have heq' : q z = q x := by
        simpa only [H,paste_outside q U h hx,paste_outside q U h hz] using heq.symm
      exact (hsingle x hx z heq').symm
  let e := (Equiv.ofBijective H ⟨hI,hS⟩).toHomeomorphOfContinuousClosed hc hcl
  refine ⟨e,fun x => ?_,fun x hx => ?_⟩
  · change dist (q x) (pasteAnnulus q U h x) < η x
    by_cases hxU : x ∈ U
    · rw [show x = (⟨x,hxU⟩ : ↥U).val from rfl,paste_inside]
      exact (he ⟨x,hxU⟩).trans_le (min_le_left _ _)
    · rw [paste_outside q U h hxU,dist_self]
      exact hp x
  · change pasteAnnulus q U h x = q x
    by_cases hxU : x ∈ U
    · rw [show x = (⟨x,hxU⟩ : ↥U).val from rfl,paste_inside]
      exact congrArg Subtype.val (hfix ⟨x,hxU⟩ hx)
    · exact paste_outside q U h hxU

theorem compactCoreBridge_holds : compactCoreBridgeTarget := by
  intro X Y _ _ q U A hproper hsur hU hV hsat hsingle S T _ _ _ _ d happ
  exact splice_relative q U A hproper hsur hU hV hsat hsingle
    (compact_core_relative q U A S T d happ)
end Poincare4D.BetaSphereBridge
