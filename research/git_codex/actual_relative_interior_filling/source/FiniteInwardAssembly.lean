import LocalInwardPush
import RelativeReplacementComposition

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeInteriorFilling
open ManifoldRelativeImmersion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace HFour X] [IsManifold JFour ∞ X]

theorem remaining_hit_preserves_interior {f d : ℂ→X}
    (h : ∀ z, ¬JFour.IsInteriorPoint (d z) → d z=f z) (z : ℂ)
    (hz : JFour.IsInteriorPoint (f z)) : JFour.IsInteriorPoint (d z) := by
  by_contra hn
  exact hn (h z hn ▸ hz)

/-- Compact original source cores in genuine native boundary charts. The
cover does not require the original map to be interior-valued. -/
theorem choose_native_cores (f : ℂ→X) (hf : Continuous f) (K : Set ℂ) (hK : IsCompact K) :
    ∃ (I : Finset K) (core : K→Set ℂ),
      (∀ i, IsCompact (core i)) ∧
      (∀ i, MapsTo f (core i) (actualHalfspaceChart (f i.val)).source) ∧
      K⊆⋃ i∈I, core i := by
  have hloc : ∀ i : K, ∃ V : Set ℂ, IsOpen V ∧ i.val∈V ∧
      closure V⊆f⁻¹'(actualHalfspaceChart (f i.val)).source ∧ IsCompact (closure V) := by
    intro i
    have ho := (actualHalfspaceChart (f i.val)).open_source.preimage hf
    have hz : i.val∈f⁻¹'(actualHalfspaceChart (f i.val)).source :=
      mem_actualHalfspaceChart_source (f i.val)
    obtain ⟨V,hVo,hzV,hVc,hV⟩ := exists_open_between_and_isCompact_closure
      isCompact_singleton ho (singleton_subset_iff.mpr hz)
    exact ⟨V,hVo,hzV (mem_singleton _),hVc,hV⟩
  choose V hVo hzV hVe hVc using hloc
  obtain ⟨I,hI⟩ := hK.elim_finite_subcover V hVo (fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,hzV _⟩)
  exact ⟨I,fun i=>closure (V i),hVc,hVe,hI.trans
    (iUnion₂_mono fun i _=>subset_closure)⟩

/-- Actual finite inward induction. A later chart only needs to contain
its *remaining* bad core: those values equal the ORIGINAL map. This avoids
inventing global chart containment for intermediate maps. -/
theorem finite_native_inward {ι : Type} [DecidableEq ι]
    (I : Finset ι) (e : ι→PartialDiffeomorph JFour JFour X HFour ∞)
    (core : ι→Set ℂ) (hc : ∀ i, IsCompact (core i))
    (f : ℂ→X) (hf : Continuous f) (P : Set ℂ) (hP : IsClosed P)
    (he : ∀ i, MapsTo f (core i) (e i).source)
    (hPi : ∀ z∈P, JFour.IsInteriorPoint (f z)) :
    ∃ d : ℂ→X, RelativeReplacement f d Pᶜ ∧
      (∀ i∈I, ∀ z∈core i, JFour.IsInteriorPoint (d z)) ∧
      ∀ z, ¬JFour.IsInteriorPoint (d z) → d z=f z := by
  induction I using Finset.induction_on with
  | empty => exact ⟨f,relativeReplacement_refl f hf Pᶜ,by simp,fun _ _=>rfl⟩
  | @insert i I _ ih =>
    obtain ⟨d,hdrep,hdcore,hdorig⟩ := ih
    let L := core i ∩ {z | ¬JFour.IsInteriorPoint (d z)}
    have hbad : IsClosed {z | ¬JFour.IsInteriorPoint (d z)} :=
      ((JFour.isOpen_interior (n:=∞) (by simp)).preimage hdrep.1).isClosed_compl
    have hL : IsCompact L := (hc i).inter_right hbad
    have hLe : MapsTo d L (e i).source := by
      intro z hz
      rw [hdorig z hz.2]
      exact he i hz.1
    have hLP : Disjoint L P := by
      apply Set.disjoint_left.mpr
      intro z hz hzP
      exact hz.2 (remaining_hit_preserves_interior hdorig z (hPi z hzP))
    obtain ⟨g,hgrep,hgL,hgorig⟩ := localInwardPushTarget_holds X (e i) d L P
      hdrep.1 hL hP hLe hLP
    have hrep := relativeReplacement_trans hf hdrep hgrep
    refine ⟨g,by simpa only [union_self] using hrep,?_,?_⟩
    · intro j hj z hz
      rcases Finset.mem_insert.mp hj with rfl|hj
      · by_cases hdz : JFour.IsInteriorPoint (d z)
        · exact remaining_hit_preserves_interior hgorig z hdz
        · exact hgL z ⟨hz,hdz⟩
      · exact remaining_hit_preserves_interior hgorig z (hdcore j hj z hz)
    · intro z hz
      have heq := hgorig z hz
      have hdz : ¬JFour.IsInteriorPoint (d z) := fun hi=>hz (heq.symm ▸ hi)
      exact heq.trans (hdorig z hdz)

/-- Genuine compact-source relative interior replacement from the original
continuous map. No inward flow, global collar, or desired map is an input. -/
theorem compact_relative_interior (f : ℂ→X) (hf : Continuous f)
    (S P : Set ℂ) (hS : IsCompact S) (hP : IsClosed P)
    (hPi : ∀ z∈P, JFour.IsInteriorPoint (f z)) :
    ∃ d : ℂ→X, RelativeReplacement f d Pᶜ ∧
      ∀ z∈S, JFour.IsInteriorPoint (d z) := by
  let K := S ∩ {z | ¬JFour.IsInteriorPoint (f z)}
  have hK : IsCompact K := hS.inter_right
    (((JFour.isOpen_interior (n:=∞) (by simp)).preimage hf).isClosed_compl)
  obtain ⟨I,core,hc,he,hcover⟩ := choose_native_cores f hf K hK
  obtain ⟨d,hr,hi,hold⟩ := finite_native_inward I
    (fun i=>actualHalfspaceChart (f i.val)) core hc f hf P hP he hPi
  refine ⟨d,hr,?_⟩
  intro z hz
  by_contra hn
  have hfz : ¬JFour.IsInteriorPoint (f z) := fun hfz=>hn ((hold z hn).symm ▸ hfz)
  obtain ⟨i,hiI,hzcore⟩ := mem_iUnion₂.mp (hcover ⟨hz,hfz⟩)
  exact hn (hi i hiI z hzcore)

end Poincare4D.ActualRelativeInteriorFilling
