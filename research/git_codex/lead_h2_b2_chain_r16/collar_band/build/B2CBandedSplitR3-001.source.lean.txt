import B2CStatementsR3
import B2CRebuildState
import LocalBumpShift
import Mathlib.Order.Interval.Set.Infinite
import DifferentialGeometry.Geometry.Operator.Laplacian.Minimum

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ActualNativeCriticalValueShift DifferentialGeometry.Geometry.Operator

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {Z : RelTriad U} {D : BoundaryData Z}

/-- A small supported move assigns one native interior critical point a
height distinct from every original critical value. At the other critical
points the height stays fixed, and all critical locations and indices persist. -/
private theorem exists_band_isolated_height_update (A : AdmissibleInputR3 D)
    (S : MorseState D) (hband : ∀ x ∈ Crit S, S.f x ∈ Ioo A.δ (1-A.δ))
    {p : W U} (hp : p ∈ Crit S) (hpI : nativeModel.IsInteriorPoint p) :
    ∃ M : B2CPhysicalHeightUpdate S,
      (∀ x ∈ Crit S, morseIndex nativeModel M.f x = Index S x) ∧
      (∀ x ∈ Crit S, x ≠ p → M.f x = S.f x) ∧
      (∀ x ∈ Crit S, M.f p ≠ S.f x) ∧ M.f p ∈ Ioo A.δ (1-A.δ) ∧
      ∀ x ∈ Crit S, (S.f p < S.f x → M.f p < S.f x) ∧
        (S.f x < S.f p → S.f x < M.f p) := by
  have hA := A.toAdmissibleInput
  let c := DifferentialGeometry.Manifold.interiorChart nativeModel ∞ p
  let G := interior Z.carrier \ closure D.N
  let O := (G ∩ c.source) \ (Crit S \ {p})
  have hpG : p ∈ G := ⟨(S.critical_interior p hp.1 hp.2).1,
    fun h => disjoint_left.mp (critical_disjoint_closed_collarR2 hA S) hp h⟩
  have hpC : p ∈ c.source :=
    (DifferentialGeometry.Manifold.mem_interiorChart_source_iff nativeModel ∞ p).mpr hpI
  have hO : IsOpen O := ((isOpen_interior.sdiff isClosed_closure).inter c.open_source).sdiff
    (S.critical.subset sdiff_subset).isClosed
  have hpO : p ∈ O := ⟨⟨hpG,hpC⟩,fun h => h.2 (by simp)⟩
  have hu : ∀ x ∈ O, IsCriticalPointAt nativeModel S.f x → x = p := by
    intro x hx hc
    by_contra he
    exact hx.2 ⟨⟨interior_subset hx.1.1.1,hc⟩,he⟩
  have hev := eventually_exists_local_bump_shift S.smooth c O hO hpO
    (fun _ h => h.1.2) (a := (-1 : ℝ)) (b := 2)
    (fun x h => by
      have hr := S.range x (interior_subset h.1.1.1)
      exact ⟨by linarith [hr.1],by linarith [hr.2]⟩) hu
  have hnear : ∀ᶠ ε : ℝ in 𝓝 0, S.f p + ε ∈ Ioo A.δ (1-A.δ) ∧
      ∀ x ∈ Crit S, (S.f p < S.f x → S.f p + ε < S.f x) ∧
        (S.f x < S.f p → S.f x < S.f p + ε) := by
    have hcont : Continuous (fun ε : ℝ => S.f p + ε) := continuous_const.add continuous_id
    have hJ : ∀ᶠ ε : ℝ in 𝓝 0, S.f p + ε ∈ Ioo A.δ (1-A.δ) :=
      hcont.continuousAt.preimage_mem_nhds
        (by simpa only [add_zero] using (Ioo_mem_nhds (hband p hp).1 (hband p hp).2))
    refine hJ.and (S.critical.eventually_all.mpr fun x _ => ?_)
    refine Filter.Eventually.and ?_ ?_
    · by_cases h : S.f p < S.f x
      · have H : ∀ᶠ ε : ℝ in 𝓝 0, S.f p + ε < S.f x := by
          have H' : Iio (S.f x) ∈ 𝓝 ((fun ε : ℝ => S.f p + ε) 0) := by
            simpa only [add_zero] using Iio_mem_nhds h
          exact hcont.continuousAt.preimage_mem_nhds H' 
        exact H.mono (fun _ hh _ => hh)
      · exact Filter.Eventually.of_forall (fun _ hh => (h hh).elim)
    · by_cases h : S.f x < S.f p
      · have H : ∀ᶠ ε : ℝ in 𝓝 0, S.f x < S.f p + ε := by
          have H' : Ioi (S.f x) ∈ 𝓝 ((fun ε : ℝ => S.f p + ε) 0) := by
            simpa only [add_zero] using Ioi_mem_nhds h
          exact hcont.continuousAt.preimage_mem_nhds H' 
        exact H.mono (fun _ hh _ => hh)
      · exact Filter.Eventually.of_forall (fun _ hh => (h hh).elim)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hev.and hnear)
  let old : Set ℝ := (fun ε : ℝ => S.f p + ε) ⁻¹' (S.f '' Crit S)
  have hCold : old.Finite :=
    (S.critical.image S.f).preimage (fun _ _ _ _ h => add_left_cancel h)
  have hbInf : (ball (0 : ℝ) δ).Infinite := by
    rw [Real.ball_eq_Ioo]
    apply Set.Ioo_infinite
    linarith
  obtain ⟨ε,hε,hnew⟩ := (hbInf.sdiff hCold).nonempty
  obtain ⟨hevs,hεband, hεcompare⟩ := hball hε
  obtain ⟨g,K,hK,hKO,hEq,hG,_,hshape,hgp,hother⟩ := hevs
  have hphys (x : W U) (hx : x ∈ K) : nativeModel.IsInteriorPoint x :=
    DifferentialGeometry.Manifold.isInteriorPoint_of_mem_interiorChart_source
      nativeModel ∞ (by simp) (hKO hx).1.2
  have hgpRange : g p ∈ Icc (0 : ℝ) 1 := by
    rw [hgp]
    exact ⟨by linarith [A.δ_pos,hεband.1],by linarith [A.δ_pos,hεband.2]⟩
  have hValues (x : W U) (hx : x ∈ Crit S) : g x ∈ Icc (0 : ℝ) 1 := by
    by_cases h : x = p
    · exact h.symm ▸ hgpRange
    · rw [hother x hx.2 h]
      exact S.range x hx.1
  have hRange (x : W U) (hx : x ∈ Z.carrier) : g x ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨m,hm,hmin⟩ :=
      Z.compact.exists_isMinOn ⟨x,hx⟩ hG.continuous.continuousOn
    obtain ⟨n,hn,hmax⟩ :=
      Z.compact.exists_isMaxOn ⟨x,hx⟩ hG.continuous.continuousOn
    refine ⟨LE.le.trans ?_ (hmin hx),(hmax hx).trans ?_⟩
    · by_cases hmK : m ∈ K
      · have hlocal : IsLocalMin g m :=
          mem_of_superset (isOpen_interior.mem_nhds (hKO hmK).1.1.1)
            (fun _ h => hmin (interior_subset h))
        have hc : IsCriticalPointAt nativeModel g m :=
          mfderiv_eq_zero_at_spatial_min_of_isInteriorPoint hlocal (hphys m hmK)
            (hG.mdifferentiableAt (by simp))
        exact (hValues m ⟨hm,((hshape m).critical_iff S.smooth).mp hc⟩).1
      · rw [hEq hmK]
        exact (S.range m hm).1
    · by_cases hnK : n ∈ K
      · have hlocal : IsLocalMax g n :=
          mem_of_superset (isOpen_interior.mem_nhds (hKO hnK).1.1.1)
            (fun _ h => hmax (interior_subset h))
        have hc0 := mfderiv_eq_zero_at_spatial_min_of_isInteriorPoint (I := nativeModel)
          hlocal.neg (hphys n hnK) (hG.neg.mdifferentiableAt (by simp))
        change mfderiv nativeModel 𝓘(ℝ,ℝ) (-g) n = 0 at hc0
        rw [mfderiv_neg] at hc0
        have hc : IsCriticalPointAt nativeModel g n := neg_eq_zero.mp hc0
        exact (hValues n ⟨hn,((hshape n).critical_iff S.smooth).mp hc⟩).2
      · rw [hEq hnK]
        exact (S.range n hn).2
  refine ⟨{
    f := g
    smooth := hG
    nondegenerate := fun x hx hc => ((hshape x).nondegenerate_iff S.smooth).mpr
      (S.nondegenerate x hx (((hshape x).critical_iff S.smooth).mp hc))
    range := hRange
    K := K
    compact := hK
    clear := fun _ h => (hKO h).1.1
    physical := hphys
    eq_off := hEq
    crit := fun x => (hshape x).critical_iff S.smooth
  },?_,?_,?_,?_,?_⟩
  · exact fun x hx => (hshape x).index_eq hx.2
  · exact fun x hx => hother x hx.2
  · intro x hx he
    apply hnew
    exact ⟨x,hx,he.symm.trans hgp⟩
  · change g p ∈ Ioo A.δ (1-A.δ)
    rwa [hgp]
  · simpa only [hgp] using hεcompare

private def collisions (S : MorseState D) : Set (W U × W U) :=
  {r | r.1 ∈ Crit S ∧ r.2 ∈ Crit S ∧ r.1 ≠ r.2 ∧ S.f r.1 = S.f r.2}

omit [T2Space P] in
private theorem collisions_finite (S : MorseState D) : (collisions S).Finite :=
  (S.critical.prod S.critical).subset (fun _ hr => ⟨hr.1,hr.2.1⟩)

/-- The actual tied-height splitting on an admissible state with native
interior centers. The compact extremum argument controls endpoint
critical values as well, and every move has joint support. -/
theorem split_banded_critical_heights [SigmaCompactSpace (W U)]
    (A : AdmissibleInputR3 D) (S : MorseState D)
    (hBand : ∀ x ∈ Crit S, S.f x ∈ Ioo A.δ (1-A.δ))
    (hI : ∀ x ∈ Crit S, nativeModel.IsInteriorPoint x) :
    ∃ T : MorseState D, Changes S T ∧ Crit T = Crit S ∧
      (∀ x ∈ Crit T, Index T x = Index S x) ∧ InjOn T.f (Crit T) ∧
      (∀ x ∈ Crit T, T.f x ∈ Ioo A.δ (1-A.δ)) ∧
      ∀ x ∈ Crit S, ∀ y ∈ Crit S, S.f x < S.f y → T.f x < T.f y := by
  have hA := A.toAdmissibleInput
  generalize hn : (collisions S).ncard = n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hinj : InjOn S.f (Crit S)
    · exact ⟨S,b2c_changes_refl S,rfl,fun _ _ => rfl,hinj,hBand,fun _ _ _ _ h => h⟩
    have hSome : (collisions S).Nonempty := by
      by_contra h
      apply hinj
      intro x hx y hy he
      by_contra hne
      exact h ⟨(x,y),hx,hy,hne,he⟩
    obtain ⟨⟨p,q⟩,hpq⟩ := hSome
    have hp : p ∈ Crit S := hpq.1
    obtain ⟨M,hindex,hstay,hnew,hnewBand,hnewCompare⟩ :=
      exists_band_isolated_height_update A S hBand hp (hI p hp)
    obtain ⟨T,hST,he⟩ := rebuild_physical_height_state hA M hI
    have hc : Crit T = Crit S := by
      ext x
      change (x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel T.f x) ↔
        (x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel S.f x)
      rw [he, M.crit]
    have hix (x : W U) (hx : x ∈ Crit T) : Index T x = Index S x := by
      change morseIndex nativeModel T.f x = Index S x
      rw [he]
      exact hindex x (hc ▸ hx)
    have huneq (x : W U) (hx : x ∈ Crit S) (hne : x ≠ p) : T.f p ≠ T.f x := by
      rw [he,hstay x hx hne]
      exact hnew x hx
    have hsub : collisions T ⊆ collisions S := by
      rintro ⟨x,y⟩ ht
      obtain ⟨hx,hy,hne,hEq⟩ := show
          x ∈ Crit T ∧ y ∈ Crit T ∧ x ≠ y ∧ T.f x = T.f y from ht
      have hxs : x ∈ Crit S := hc ▸ hx
      have hys : y ∈ Crit S := hc ▸ hy
      have hxp : x ≠ p := fun h => huneq y hys (h ▸ hne.symm) (h ▸ hEq)
      have hyp : y ≠ p := fun h => huneq x hxs (h ▸ hne) (h ▸ hEq.symm)
      have hVal : S.f x = S.f y := by simpa only [he,hstay x hxs hxp,hstay y hys hyp] using hEq
      exact ⟨hxs,hys,hne,hVal⟩
    have hmiss : (p,q) ∉ collisions T := fun h =>
      huneq q hpq.2.1 hpq.2.2.1.symm h.2.2.2
    have hlt : (collisions T).ncard < n := by
      rw [← hn]
      exact ncard_lt_ncard (ssubset_of_subset_of_ne hsub (fun h => hmiss (h.symm ▸ hpq)))
        (collisions_finite S)
    have hTI (x : W U) (hx : x ∈ Crit T) := hI x (hc ▸ hx)
    have hTBand (x : W U) (hx : x ∈ Crit T) : T.f x ∈ Ioo A.δ (1-A.δ) := by
      have hxs : x ∈ Crit S := hc ▸ hx
      by_cases hx' : x = p
      · subst x
        simpa only [he] using hnewBand
      · rw [he,hstay x hxs hx']
        exact hBand x hxs
    have hcmp (x : W U) (hx : x ∈ Crit S) (y : W U) (hy : y ∈ Crit S)
        (hxy : S.f x < S.f y) : T.f x < T.f y := by
      rw [he]
      by_cases hxp : x = p
      · subst x
        rw [hstay y hy (fun h => (lt_irrefl _) (h ▸ hxy))]
        exact (hnewCompare y hy).1 hxy
      · rw [hstay x hx hxp]
        by_cases hyp : y = p
        · subst y
          exact (hnewCompare x hx).2 hxy
        · rwa [hstay y hy hyp]
    obtain ⟨R,hTR,hRc,hRi,hRinj,hRB,hRcmp⟩ := ih _ hlt T hTBand hTI rfl
    exact ⟨R,b2c_changes_trans hST hTR,hRc.trans hc,
      fun x hx => (hRi x hx).trans (hix x (hRc ▸ hx)), hRinj,hRB,
      fun x hx y hy hxy => hRcmp x (hc.symm ▸ hx) y (hc.symm ▸ hy) (hcmp x hx y hy hxy)⟩

end Poincare4D.B2S
