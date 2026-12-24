import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_AlignedPartner5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Uniform thin-neighborhood control of all offset pole hits of an aligned
partner, including preservation of the local transverse intersection sign. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold RealInnerProductSpace

private lemma exists_uniform_fiber_ball_aligned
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

/-- All sufficiently small normal offsets of an aligned partner hit the
chosen attaching sphere exactly once at the south pole. The actual hit
points of distinct offsets are distinct, the transverse sign is unchanged,
and all prescribed closed obstacles missing the unshifted core remain
avoided on the thickened offset family. -/
theorem exists_step3_alignedPartner_poleHits_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K₁ K₂ : Set M}
    (A : AnnularCInfFramedSphere M K₁) (G : AnnularCInfFramedSphere M K₂)
    (hAinj : Function.Injective A.core)
    (x₀ : SphereS2) (hpt : A.core x₀=G.core southPoleS2)
    (hunique : ∀ w : SphereS2,G.core w∈Set.range A.core → w=southPoleS2)
    (hfixed : ∀ v : ClosedD2,G.framing (southPoleS2,v)∈Set.range A.core)
    (htrans : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A x₀)
      (annularSphereLocalCoreMap4D G southPoleS2) (sphereLocalCoord4D x₀)
      (sphereLocalCoord4D southPoleS2)≠0)
    {Bad : Set M} (hBad : IsClosed Bad) (hclear : Disjoint (Set.range G.core) Bad) :
    ∃ ρ>0, ρ≤1/4 ∧
      (∀ (v : ClosedD2), ‖v.1‖<ρ → ∀ w : SphereS2,
        G.framing (w,v)∈Set.range A.core ↔ w=southPoleS2) ∧
      (∀ (v : ClosedD2), ‖v.1‖<ρ → ∀ w : SphereS2,G.framing (w,v)∉Bad) ∧
      Set.InjOn (fun v : ClosedD2=>G.framing (southPoleS2,v)) {v | ‖v.1‖<ρ} ∧
      (∀ (v : Euc 2), ‖v‖<ρ → ∀ (r : ℝ) (hr : 0<r) (hb : ‖v‖+r≤1),
        let Gv := G.shiftFrame v r hr hb
        (∃! x : SphereS2,A.core x=Gv.core southPoleS2) ∧
        ∀ x : SphereS2, A.core x=Gv.core southPoleS2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A x)
            (annularSphereLocalCoreMap4D Gv southPoleS2) (sphereLocalCoord4D x)
            (sphereLocalCoord4D southPoleS2)=
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A x₀)
            (annularSphereLocalCoreMap4D G southPoleS2) (sphereLocalCoord4D x₀)
            (sphereLocalCoord4D southPoleS2)) := by
  have hcp : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0:Euc 3) 1)
  obtain ⟨W₁,W₂,r,hW₁,hx₀,_,hW₂,hy₀,_,hr,hrle,hpers⟩ :=
    exists_local_transverse_persistence_8d orient A G isOpen_univ isOpen_univ
      x₀ southPoleS2 (mem_univ _) (mem_univ _) hpt htrans
  have hshiftA : (A.shiftFrame 0 1 one_pos (by simp)).core=A.core := by
    apply DFunLike.ext _ _
    intro x
    change A.framing (x,⟨0+(1:ℝ) • 0,_⟩)=A.core x
    simp [FramedImmersedSphere.core]
  have hshiftA_loc (x : SphereS2) :
      annularSphereLocalCoreMap4D (A.shiftFrame 0 1 one_pos (by simp)) x=annularSphereLocalCoreMap4D A x := by
    funext u
    change A.extMap (sphereLocalParam4D x u,0+(1:ℝ) • 0)=_
    simp [annularSphereLocalCoreMap4D,annularLocalCoreMap4D]
  have hpers' (v : Euc 2) (hv : ‖v‖<r) (s : ℝ) (hs : 0<s) (hb : ‖v‖+s≤1) :
      let Gv := G.shiftFrame v s hs hb
      (∃! q : SphereS2×SphereS2,q.1∈W₁ ∧ q.2∈W₂ ∧ A.core q.1=Gv.core q.2) ∧
      ∀ q : SphereS2×SphereS2,q.1∈W₁ → q.2∈W₂ → A.core q.1=Gv.core q.2 →
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A q.1)
          (annularSphereLocalCoreMap4D Gv q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2)=
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A x₀)
          (annularSphereLocalCoreMap4D G southPoleS2) (sphereLocalCoord4D x₀)
          (sphereLocalCoord4D southPoleS2) := by
    simpa only [hshiftA,hshiftA_loc] using hpers 0 v (by simpa using hr) hv 1 s one_pos hs (by simp) hb
  let P_bad : Set (SphereS2×SphereS2) := (W₁ ×ˢ W₂)ᶜ
  have hP_bad : IsCompact P_bad := (hW₁.prod hW₂).isClosed_compl.isCompact
  have hP_ne (q : SphereS2×SphereS2) (hq : q∈P_bad) : A.core q.1≠G.core q.2 := by
    intro he
    have hq₂ := hunique q.2 ⟨q.1,he⟩
    have hq₁ : q.1=x₀ := hAinj (by rw [he,hq₂]; exact hpt.symm)
    exact hq ⟨hq₁.symm ▸ hx₀,hq₂.symm ▸ hy₀⟩
  let z₀ : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  let O_ne : Set ((SphereS2×SphereS2)×ClosedD2) :=
    {z | A.core z.1.1≠G.framing (z.1.2,z.2)}
  have hO_ne : IsOpen O_ne := isOpen_ne_fun
    (A.core.continuous.comp (continuous_fst.comp continuous_fst))
    (G.framing.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  obtain ⟨r₁,hr₁,hs₁⟩ := exists_uniform_fiber_ball_aligned hP_bad z₀ hO_ne
    (fun q hq=>hP_ne q hq)
  let O_bad : Set (SphereS2×ClosedD2) := G.framing ⁻¹' Badᶜ
  obtain ⟨r₂,hr₂,hs₂⟩ := exists_uniform_fiber_ball_aligned
    (show IsCompact (Set.univ : Set SphereS2) from isCompact_univ) z₀
    (hBad.isOpen_compl.preimage G.framing.continuous)
    (fun x (_ : x∈Set.univ)=>show G.core x∉Bad from Set.disjoint_left.mp hclear ⟨x,rfl⟩)
  obtain ⟨U,hU,hinj⟩ := G.locally_injective (southPoleS2,z₀)
  obtain ⟨r₃,hr₃,hr₃U⟩ := Metric.mem_nhds_iff.mp hU
  let ρ := min r (min r₁ (min r₂ r₃))
  have hρ : 0<ρ := lt_min hr (lt_min hr₁ (lt_min hr₂ hr₃))
  have hρr : ρ≤r := min_le_left _ _
  have hρ1 : ρ≤r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ2 : ρ≤r₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ3 : ρ≤r₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρle : ρ≤1/4 := hρr.trans hrle
  have hpairW (v : ClosedD2) (hv : ‖v.1‖<ρ) (q : SphereS2×SphereS2)
      (hq : A.core q.1=G.framing (q.2,v)) : q.1∈W₁ ∧ q.2∈W₂ := by
    have hn : q∉P_bad := by
      intro hbad
      exact hs₁ q hbad v (by simpa [z₀,Subtype.dist_eq,dist_eq_norm] using hv.trans_le hρ1) hq
    exact not_not.mp hn
  have hshift_eq (v : Euc 2) (s : ℝ) (hs : 0<s) (hb : ‖v‖+s≤1) (w : SphereS2) :
      (G.shiftFrame v s hs hb).core w=G.framing (w,⟨v,mem_closedBall_zero_iff.mpr (by linarith)⟩) := by
    change G.framing (w,⟨v+s • 0,_⟩)=_
    congr 1
    exact Prod.ext rfl (Subtype.ext (by simp))
  have hhit_unique (v : ClosedD2) (hv : ‖v.1‖<ρ) :
      ∀ w : SphereS2,G.framing (w,v)∈Set.range A.core ↔ w=southPoleS2 := by
    intro w
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨y,hy⟩ := hfixed v
      have hwr := hpairW v hv (x,w) hx
      have hsr := hpairW v hv (y,southPoleS2) hy
      have hb : ‖v.1‖+(1/4:ℝ)≤1 := by linarith [hρle]
      obtain ⟨q,hq,huniq⟩ := (hpers' v.1 (hv.trans_le hρr) (1/4) (by norm_num) hb).1
      have hxq : (x,w)=q := huniq (x,w) ⟨hwr.1,hwr.2,by rw [hshift_eq];exact hx⟩
      have hyq : (y,southPoleS2)=q := huniq (y,southPoleS2) ⟨hsr.1,hsr.2,by rw [hshift_eq];exact hy⟩
      exact congrArg Prod.snd (hxq.trans hyq.symm)
    · rintro rfl;exact hfixed v
  refine ⟨ρ,hρ,hρle,hhit_unique,?_,?_,?_⟩
  · intro v hv w
    exact hs₂ w (mem_univ _) v (by simpa [z₀,Subtype.dist_eq,dist_eq_norm] using hv.trans_le hρ2)
  · intro v hv w hw he
    have hmem (u : ClosedD2) (hu : ‖u.1‖<ρ) : (southPoleS2,u)∈U := by
      apply hr₃U
      rw [Metric.mem_ball,Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
      simpa [z₀,Subtype.dist_eq,dist_eq_norm] using hu.trans_le hρ3
    exact congrArg Prod.snd (hinj (hmem v hv) (hmem w hw) he)
  · intro v hv s hs hb
    let vv : ClosedD2 := ⟨v,mem_closedBall_zero_iff.mpr (by linarith)⟩
    obtain ⟨x,hx⟩ := hfixed vv
    have hx' : A.core x=(G.shiftFrame v s hs hb).core southPoleS2 := by rw [hshift_eq];exact hx
    refine ⟨⟨x,hx',fun y hy=>hAinj (hy.trans hx'.symm)⟩,?_⟩
    intro y hy
    have hyy : A.core y=G.framing (southPoleS2,vv) := by rw [hshift_eq] at hy;exact hy
    have hW := hpairW vv hv (y,southPoleS2) hyy
    exact (hpers' v (hv.trans_le hρr) s hs hb).2 (y,southPoleS2) hW.1 hW.2 hy

#print axioms exists_step3_alignedPartner_poleHits_4d
end Poincare4DModern.Outer
