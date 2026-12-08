import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3_04B2a_ConfinedPipeStep4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_38_Stage0BBPairTransfer4D

/-! A local geometric cap-piping step, rather than an arbitrarily small
perturbation. This isolates precisely the geometric-dual and corridor
inputs needed to remove one intersection with a fixed B-side cap.
The upstream contraction spheres are not asserted to meet those inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {K : Set M} {b_F b_D : FramedDiskBoundary M K}

/-- Concrete data to pipe one hit of `D` on a fixed cap `F`
into a sphere geometrically dual to `F`. Only the sphere pole
may hit `F`; the connecting subdisc is embedded in the core of `F`. -/
structure CdxUltra25BLocalDualPipePlan
    (orient : SmoothOrientation4D M) (F : SmoothCap4D b_F) (D : SmoothCap4D b_D)
    (Z : Set M) where
  g : CInfFramedSphere M K
  hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (y, v)) ∘ sphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))
  Φ : Euc 2 ≃ₜ Euc 2
  hΦ_cd : ContDiff ℝ ∞ Φ
  hΦ_inv : ContDiff ℝ ∞ Φ.symm
  hΦ_open : Φ '' ClosedD2 ⊆ OpenD2
  hF_no_dp : ∀ x₁ ∈ Φ '' ClosedD2, ∀ x₂ : ClosedD2,
    F.disc.core x₂ = discCoreMap4D F.disc x₁ → x₂.1 = x₁
  xs : Euc 2
  xe : Euc 2
  hxs : xs ∈ OpenD2
  hxe : xe ∈ OpenD2
  hne : xs ≠ xe
  y_D : Euc 2
  hy_D : y_D ∈ OpenD2
  hDF_eq : discCoreMap4D D.disc y_D = discCoreMap4D F.disc (Φ xs)
  hDF_tr : manifoldTransverseSign4D orient (discCoreMap4D D.disc)
    (discCoreMap4D F.disc) y_D (Φ xs) ≠ 0
  pole : SphereS2
  hgF_eq : g.core pole = discCoreMap4D F.disc (Φ xe)
  hgF_tr : manifoldTransverseSign4D orient (discCoreMap4D F.disc)
    (sphereLocalCoreMap4D g pole) (Φ xe) (sphereLocalCoord4D pole) ≠ 0
  hD_only : ∀ x : ClosedD2, D.disc.core x ∈ discCoreMap4D F.disc '' (Φ '' OpenD2) →
    x.1 = y_D
  hg_global : ∀ w : SphereS2, g.core w ∈ Set.range F.disc.core → w = pole
  C_avoid : Set M
  hC_cpt : IsCompact C_avoid
  hC_disj : Disjoint (discCoreMap4D F.disc '' (Φ '' OpenD2)) C_avoid
  hBdy_sub : Set.range b_D.map ∩ Set.range F.disc.framing ⊆ C_avoid
  hZ_sub : Z ∩ Set.range F.disc.framing ⊆ C_avoid
  hg_bdy : Disjoint (Set.range g.framing) (Set.range b_D.map)
  hg_Z : ∀ w : SphereS2, w ≠ pole → g.core w ∉ Z
  ρ : ℝ
  hρ : 0 < ρ
  hρ_inner : Metric.closedBall y_D ρ ⊆ Metric.ball (0 : Euc 2) (1/2)

/-- A single geometric-dual pipe gives a new genuine smooth framed
cap with exact fixed outer-half framing. Its core introduces no new
hits on the chosen fixed cap; the specified hit is removed. Any
additional obstacle `Z` cleared by the old core remains cleared.
The bound on the union of the three geometry carriers directly
supplies the original diameter bound on the new framing. -/
theorem cdxUltra25B_localDualPipe_remove_hit
    (orient : SmoothOrientation4D M) (F : SmoothCap4D b_F) (D : SmoothCap4D b_D)
    (Z : Set M) (T : CdxUltra25BLocalDualPipePlan orient F D Z)
    (hZ : ∀ u : ClosedD2, ‖u.1‖ < 1/2 → D.disc.core u ∉ Z)
    (r : M → HalfLine) (η : ControlRadius)
    (hDiam : HasControlDiameter r η
      (Set.range D.disc.framing ∪ Set.range F.disc.framing ∪ Set.range T.g.framing)) :
    ∃ (D' : SmoothCap4D b_D) (ρ₀ : ℝ),
      0 < ρ₀ ∧ ρ₀ < T.ρ ∧
      (∀ p : StandardHandle, (1/2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        D'.disc.framing p = D.disc.framing p) ∧
      HasControlDiameter r η (Set.range D'.disc.framing) ∧
      (∀ u : ClosedD2, ‖u.1‖ < 1/2 → D'.disc.core u ∉ Z) ∧
      (∀ u : ClosedD2, ρ₀ ≤ ‖u.1 - T.y_D‖ → D'.disc.core u = D.disc.core u) ∧
      (∀ u : ClosedD2, ‖u.1 - T.y_D‖ < ρ₀ → D'.disc.core u ∉ Set.range F.disc.core) ∧
      {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = F.disc.core p.2} ⊂
        {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = F.disc.core p.2} := by
  have hb : Metric.closedBall T.y_D T.ρ ⊆ OpenD2 :=
    T.hρ_inner.trans (Metric.ball_subset_ball (by norm_num))
  have hg_only (w : SphereS2) (hw : T.g.core w ∈ discCoreMap4D F.disc '' (T.Φ '' OpenD2)) :
      w = T.pole := by
    apply T.hg_global w
    obtain ⟨q,⟨a,ha,rfl⟩,he⟩ := hw
    have hq : T.Φ a ∈ ClosedD2 := T.hΦ_open ⟨a,Metric.ball_subset_closedBall ha,rfl⟩ |> Metric.ball_subset_closedBall
    exact ⟨⟨T.Φ a,hq⟩,(discCoreMap4D_eq_core F.disc ⟨T.Φ a,hq⟩).symm.trans (by simpa using he)⟩
  obtain ⟨N,ρ₀,c,flip,V,hρ₀,hρcap,hc,hscale,hBij,hVloc,hVsub,hVdisj,
    hOuter,hFrame,hCore,hCoreMap,hAnn,hAnnInj,hAnnDisj,hSphere,hSphereMap⟩ :=
    swarmV5FinalM3_confined_pipe_step orient F.disc F.bij_fderiv D.disc D.bij_fderiv
      T.g T.hg_bij T.Φ T.hΦ_cd T.hΦ_inv T.hΦ_open T.hF_no_dp
      T.hxs T.hxe T.hne T.hy_D T.hDF_eq T.hDF_tr T.pole T.hgF_eq T.hgF_tr
      T.hD_only hg_only T.hC_cpt T.hC_disj (r_tube_max := 1) (ρ_cap := T.ρ)
      (ρ_loc_max := 1) zero_lt_one T.hρ zero_lt_one hb
  have hVD : Disjoint V (Set.range b_D.map) := by
    rw [Set.disjoint_left]
    intro z hz hbdy
    exact Set.disjoint_left.mp hVdisj hz (T.hBdy_sub ⟨hbdy,hVsub hz⟩)
  have hVZ : Disjoint V Z := by
    rw [Set.disjoint_left]
    intro z hz hz'
    exact Set.disjoint_left.mp hVdisj hz (T.hZ_sub ⟨hz',hVsub hz⟩)
  let D' : SmoothCap4D b_D :=
    { disc := N
      bij_fderiv := hBij
      open_disj_bdy := by
        rw [Set.disjoint_left]
        rintro z ⟨p,hp,rfl⟩ hHit
        by_cases hR : T.ρ ≤ ‖(p.1 : Euc 2) - T.y_D‖
        · exact Set.disjoint_left.mp D.open_disj_bdy ⟨p,hp,rfl⟩ (hOuter p hR ▸ hHit)
        · rcases hFrame p (lt_of_not_ge hR) with (hD | hV) | hg
          · obtain ⟨q,hq,he⟩ := hD
            have hq' : (q.1 : Euc 2) ∈ OpenD2 := hb
              (by simpa [Metric.mem_closedBall,dist_eq_norm] using hq.le)
            exact Set.disjoint_left.mp D.open_disj_bdy ⟨q,hq',he⟩ hHit
          · exact Set.disjoint_left.mp hVD hV hHit
          · exact Set.disjoint_left.mp T.hg_bdy hg hHit }
  have hRange : Set.range D'.disc.framing ⊆
      Set.range D.disc.framing ∪ Set.range F.disc.framing ∪ Set.range T.g.framing := by
    rintro _ ⟨p,rfl⟩
    change N.framing p ∈ _
    by_cases hR : T.ρ ≤ ‖(p.1 : Euc 2) - T.y_D‖
    · rw [hOuter p hR]
      exact Or.inl (Or.inl (mem_range_self _))
    · rcases hFrame p (lt_of_not_ge hR) with (hD | hV) | hg
      · exact Or.inl (Or.inl (Set.image_subset_range _ _ hD))
      · exact Or.inl (Or.inr (hVsub hV))
      · exact Or.inr hg
  have hPole (w : Euc 2) :
      swarmW12SphereFlipHomeo T.pole flip (swarmW10StereoAtInv T.pole w) ≠ T.pole := by
    intro he
    apply swarmW10_stereoAtInv_ne T.pole w
    apply (swarmW12SphereFlipHomeo T.pole flip).injective
    rw [he,swarmW12SphereFlipHomeo_fix_pole]
  have hNoHit (u : ClosedD2) (hu : ‖u.1 - T.y_D‖ < ρ₀) :
      D'.disc.core u ∉ Set.range F.disc.core := by
    change N.core u ∉ _
    by_cases hA : (1/2 : ℝ) * ρ₀ ≤ ‖u.1 - T.y_D‖
    · exact (hAnn u hA hu).2
    · rw [hSphere u (le_of_lt (lt_of_not_ge hA))]
      exact fun h => hPole _ (T.hg_global _ h)
  have hZclear (u : ClosedD2) (hu : ‖u.1‖ < 1/2) : D'.disc.core u ∉ Z := by
    change N.core u ∉ Z
    by_cases hR : ρ₀ ≤ ‖u.1 - T.y_D‖
    · rw [hCore u hR]; exact hZ u hu
    · by_cases hA : (1/2 : ℝ) * ρ₀ ≤ ‖u.1 - T.y_D‖
      · exact fun hz => Set.disjoint_left.mp hVZ (hAnn u hA (lt_of_not_ge hR)).1 hz
      · rw [hSphere u (le_of_lt (lt_of_not_ge hA))]
        exact T.hg_Z _ (hPole _)
  refine ⟨D',ρ₀,hρ₀,hρcap,?_,HasControlDiameter.mono hRange hDiam,hZclear,hCore,hNoHit,?_⟩
  · intro p hp
    apply hOuter
    by_contra! hR
    have hh := T.hρ_inner (by simpa [Metric.mem_closedBall,dist_eq_norm] using hR.le)
    exact (not_lt_of_ge hp) (mem_ball_zero_iff.mp hh)
  · apply Set.ssubset_iff_subset_ne.mpr
    constructor
    · rintro ⟨u,v⟩ h
      change D'.disc.core u = F.disc.core v at h
      by_cases hR : ρ₀ ≤ ‖u.1 - T.y_D‖
      · exact (hCore u hR).symm.trans h
      · exact (hNoHit u (lt_of_not_ge hR) ⟨v,h.symm⟩).elim
    · intro he
      let u : ClosedD2 := ⟨T.y_D,Metric.ball_subset_closedBall T.hy_D⟩
      have hv : T.Φ T.xs ∈ ClosedD2 :=
        Metric.ball_subset_closedBall (T.hΦ_open ⟨T.xs,Metric.ball_subset_closedBall T.hxs,rfl⟩)
      let v : ClosedD2 := ⟨T.Φ T.xs,hv⟩
      have hold : (u,v) ∈ {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = F.disc.core p.2} := by
        change D.disc.core u = F.disc.core v
        rw [← discCoreMap4D_eq_core D.disc u,← discCoreMap4D_eq_core F.disc v]
        exact T.hDF_eq
      have hnew : (u,v) ∈ {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = F.disc.core p.2} :=
        he ▸ hold
      exact hNoHit u (by change ‖T.y_D - T.y_D‖ < ρ₀; simpa using hρ₀) ⟨v,hnew.symm⟩

#print axioms CdxUltra25BLocalDualPipePlan
#print axioms cdxUltra25B_localDualPipe_remove_hit
end Poincare4DModern.Core
