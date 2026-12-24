import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_FinalNeckLocalFiniteness5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothDoubleTubeAlgebra5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_ImmersedPushoffAndArc5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Use the actual A7 geometric dual to the incident attaching sphere.
Align its unique hit to the excised south pole and shrink only the normal
fibers, so the retained caps avoid all original sheets, and the entire
partner framing avoids the compactly separated Whitney collars. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

private lemma exists_uniform_fiber_ball_partner
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {S : Set X} (hS : IsCompact S) (y₀ : Y)
    {U : Set (X × Y)} (hU : IsOpen U)
    (h : ∀ x ∈ S, (x, y₀) ∈ U) :
    ∃ ρ > 0, ∀ x ∈ S, ∀ y : Y, dist y y₀ < ρ → (x, y) ∈ U := by
  have hc : IsCompact (S ×ˢ ({y₀} : Set Y)) := hS.prod isCompact_singleton
  have hsub : S ×ˢ ({y₀} : Set Y) ⊆ U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have he : y = y₀ := Set.mem_singleton_iff.mp hy
    subst y
    exact h x hx
  obtain ⟨ρ, hρ, hthick⟩ := hc.exists_thickening_subset_open hU hsub
  refine ⟨ρ, hρ, fun x hx y hy => hthick ?_⟩
  apply Metric.mem_thickening_iff.mpr
  refine ⟨(x, y₀), ⟨hx, Set.mem_singleton _⟩, ?_⟩
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  exact hy

section Partners
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {ι κ : Type} {belt : ι → AnnularCInfFramedSphere M ∅}
  {att : κ → AnnularCInfFramedSphere M ∅} {perm : ι ≃ κ} {p : ι → M}
  (D : Step3GeometricDualPackage_A7 belt att)
  (Col : Step3OuterCollarAvoidingDuals_A7 perm p D)

/-- Finite incidence for any chosen locally finite collar package; no need
to keep the original finite partition as an additional field. -/
theorem Step3OuterCollarAvoidingDuals_A7.att_incidence_finite
    (j : κ) : {k : Col.χ | Col.pairY k = j}.Finite := by
  letI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hc : IsCompact (Set.range (att j).core) := isCompact_range (att j).core.continuous
  refine (Col.C.φ_lf.finite_nonempty_inter_compact hc).subset ?_
  intro k hk
  let z : Euc4 := Core.mkEuc4 0 2 0 0
  have hzcol : z ∈ whitneyModelOuterCollar := by
    change (|((0:ℝ))| ≤ 3/2 ∧ |(2:ℝ)| ≤ 3 ∧ (0:ℝ)^2 + 0^2 ≤ 1) ∧
      (1/8:ℝ)^2 ≤ 0^2+(2-3/2)^2
    norm_num
  have hz : z ∈ whitneyModelOuterThickOpen :=
    whitneyModelOuterCollar_subset_outerThickOpen' hzcol
  have hzA : Col.C.φ k z ∈ Set.range (att (Col.pairY k)).core ∩
      (Col.C.φ k '' whitneyModelOuterThickOpen) := by
    rw [Col.C.φ_A_thick k]
    exact ⟨z,⟨hz,by norm_num [z,Core.mkEuc4]⟩,rfl⟩
  exact ⟨Col.C.φ k z,hzA.2,hk ▸ hzA.1⟩

/-- Every actual regular attaching-sphere geometric dual can be aligned
and narrowed into a regular partner with its only obstacle hit at the
excised south pole. Full framing avoids the entire closed raw collar
union (hence all L framings and Whitney boundaries), and all retained
normal disks avoid the original sphere cores. -/
theorem exists_step3_alignedPartnerDuals
    (hreg : ∀ (j : κ) (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((D.dual (Sum.inr j)).framing (w,v)) ∘
        annularSphereLocalFramedMap4D (D.dual (Sum.inr j)) w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)))) :
    ∃ G : Col.χ → AnnularCInfFramedSphere M ∅,
      (∀ k, Set.range (G k).framing ⊆ Set.range (D.dual (Sum.inr (Col.pairY k))).framing) ∧
      LocallyFinite (fun k => Set.range (G k).framing) ∧
      (∀ k (w : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((G k).framing (w,v)) ∘ annularSphereLocalFramedMap4D (G k) w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)))) ∧
      (∀ k, (G k).core southPoleS2 = (att (Col.pairY k)).core (D.s_dual (Sum.inr (Col.pairY k)))) ∧
      (∀ k w, (G k).core w ∈ (⋃ i, Set.range (SmoothOuterCollarSystem.sph belt att i).core) →
        w = southPoleS2) ∧
      (∀ k, Disjoint (Set.range (G k).framing)
        (⋃ l, closure (Col.C.φ l '' whitneyModelOuterThickOpen))) ∧
      (∀ k (w : SphereS2) (v : ClosedD2), -1/4 ≤ w.1 2 →
        (G k).framing (w,v) ∉ ⋃ i, Set.range (SmoothOuterCollarSystem.sph belt att i).core) := by
  classical
  letI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let z₀ : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  let Ocol : Set M := ⋃ l, closure (Col.C.φ l '' whitneyModelOuterThickOpen)
  let Osph : Set M := ⋃ i, Set.range (SmoothOuterCollarSystem.sph belt att i).core
  have hOcol : IsClosed Ocol := Col.C.φ_lf.closure.isClosed_iUnion fun _ => isClosed_closure
  have hsf : LocallyFinite (fun i => Set.range (SmoothOuterCollarSystem.sph belt att i).core) :=
    D.sph_framing_lf.subset fun i => (SmoothOuterCollarSystem.sph belt att i).range_core_subset
  have hOsph : IsClosed Osph :=
    hsf.isClosed_iUnion fun i =>
      (isCompact_range (SmoothOuterCollarSystem.sph belt att i).core.continuous).isClosed
  let R : Set SphereS2 := {w | -(1/4:ℝ) ≤ w.1 2}
  have hRc : IsCompact R := (isClosed_le continuous_const
    ((EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)).continuous.comp continuous_subtype_val)).isCompact
  have hG : ∀ j : κ, ∃ g : AnnularCInfFramedSphere M ∅,
      Set.range g.framing ⊆ Set.range (D.dual (Sum.inr j)).framing ∧
      (∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g.framing (w,v)) ∘ annularSphereLocalFramedMap4D g w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)))) ∧
      g.core southPoleS2 = (att j).core (D.s_dual (Sum.inr j)) ∧
      (∀ w, g.core w ∈ Osph → w = southPoleS2) ∧
      Disjoint (Set.range g.framing) Ocol ∧
      (∀ w v, w ∈ R → g.framing (w,v) ∉ Osph) := by
    intro j
    obtain ⟨Φ,hΦ⟩ := exists_so3ToSouthPoleDiffeo (D.pole (Sum.inr j))
    let g₀ := (D.dual (Sum.inr j)).reparamS2 Φ
    have hg₀reg := (D.dual (Sum.inr j)).reparamS2_bijective_fderiv Φ (hreg j)
    have hg₀hit : g₀.core southPoleS2 = (att j).core (D.s_dual (Sum.inr j)) := by
      rw [AnnularCInfFramedSphere.reparamS2_core,hΦ]
      exact (D.hit (Sum.inr j)).symm
    have hg₀unique : ∀ w, g₀.core w ∈ Osph → w = southPoleS2 := by
      intro w hw
      apply Φ.toHomeomorph.injective
      rw [hΦ]
      exact D.unique_hit_sph (Sum.inr j) _ hw
    have hg₀col : ∀ w : SphereS2, g₀.core w ∉ Ocol := by
      intro w hw
      obtain ⟨l,hl⟩ := mem_iUnion.mp hw
      apply Set.disjoint_left.mp (Col.coll_disj_dual l (Sum.inr j)) hl
      exact ⟨Φ.toHomeomorph w,rfl⟩
    have hg₀sph : ∀ w ∈ R, g₀.core w ∉ Osph := by
      intro w hw hm
      have he := hg₀unique w hm
      subst w
      change -(1/4:ℝ) ≤ -1 at hw
      linarith
    obtain ⟨r₁,hr₁,h₁⟩ := exists_uniform_fiber_ball_partner
      (isCompact_univ : IsCompact (univ : Set SphereS2)) z₀
      (hOcol.isOpen_compl.preimage g₀.framing.continuous)
      (fun w _ => hg₀col w)
    obtain ⟨r₂,hr₂,h₂⟩ := exists_uniform_fiber_ball_partner hRc z₀
      (hOsph.isOpen_compl.preimage g₀.framing.continuous) hg₀sph
    let a := min (1/2:ℝ) (min (r₁/2) (r₂/2))
    have ha : 0 < a := lt_min (by norm_num) (lt_min (half_pos hr₁) (half_pos hr₂))
    have ha1 : a ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hab : ‖(0:Euc 2)‖ + a ≤ 1 := by simpa using ha1
    let g := g₀.shiftFrame 0 a ha hab
    have hcore : g.core = g₀.core := by
      rw [show g = g₀.shiftFrame 0 a ha hab from rfl,
        AnnularCInfFramedSphere.shiftFrame_core_eq_parallelPushoff]
      rfl
    have hwidth (v : ClosedD2) :
        ‖(0:Euc 2) + a • v.1‖ < r₁ ∧ ‖(0:Euc 2) + a • v.1‖ < r₂ := by
      rw [zero_add,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
      have hv := mem_closedBall_zero_iff.mp v.2
      have hle : a * ‖v.1‖ ≤ a := by simpa using mul_le_mul_of_nonneg_left hv ha.le
      exact ⟨hle.trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)),
        hle.trans_lt (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith))⟩
    refine ⟨g,(g₀.shiftFrame_range_subset 0 a ha hab).trans
      (le_of_eq ((D.dual (Sum.inr j)).reparamS2_range_framing Φ)),
      g₀.shiftFrame_bijective_fderiv hg₀reg 0 a ha hab,?_,?_,?_,?_⟩
    · rw [hcore]; exact hg₀hit
    · rw [hcore]; exact hg₀unique
    · rw [Set.disjoint_left]
      rintro _ ⟨⟨w,v⟩,rfl⟩
      let v' : ClosedD2 := ⟨0 + a • v.1, by
        rw [mem_closedBall_zero_iff,zero_add,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
        have hv := mem_closedBall_zero_iff.mp v.2
        exact (by simpa using mul_le_mul_of_nonneg_left hv ha.le : a * ‖v.1‖ ≤ a).trans ha1⟩
      have hw := (hwidth v).1
      have hv : dist v' z₀ < r₁ := by simpa [v',z₀,Subtype.dist_eq,dist_eq_norm] using hw
      exact h₁ w (mem_univ _) v' hv
    · intro w v hw
      let v' : ClosedD2 := ⟨0 + a • v.1, by
        rw [mem_closedBall_zero_iff,zero_add,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
        have hv := mem_closedBall_zero_iff.mp v.2
        exact (by simpa using mul_le_mul_of_nonneg_left hv ha.le : a * ‖v.1‖ ≤ a).trans ha1⟩
      have hw' := (hwidth v).2
      have hv : dist v' z₀ < r₂ := by simpa [v',z₀,Subtype.dist_eq,dist_eq_norm] using hw'
      exact h₂ w hw v' hv
  choose g hgsub hgreg hghit hguniq hgcol hgsph using hG
  have hGlf : LocallyFinite (fun k : Col.χ => Set.range (g (Col.pairY k)).framing) :=
    ((step3_locallyFinite_of_finite_incidence
      (D.dual_framing_lf.comp_injective (g := Sum.inr) Sum.inr_injective)
      Col.pairY (Col.att_incidence_finite D)).subset fun k => hgsub (Col.pairY k))
  exact ⟨fun k => g (Col.pairY k),fun k => hgsub _,hGlf,fun k => hgreg _,
    fun k => hghit _,fun k => hguniq _,fun k => hgcol _,
    fun k w v hw => hgsph (Col.pairY k) w v (by change -(1/4:ℝ) ≤ w.1 2; linarith)⟩

end Partners
#print axioms Step3OuterCollarAvoidingDuals_A7.att_incidence_finite
#print axioms exists_step3_alignedPartnerDuals

end Poincare4DModern.Outer
