import Poincare4DModern.Core.OAIRegularDualLatitudeCap4D
import Poincare4DModern.Core.OAIRootBaseMeridianTransport4D

/-! Actual geometric tubing into the V3 transverse sphere along a
strict root-base guide disk, via the already compiled framed piping
engine. At the core level the chosen intersection is removed and no
other root or higher-stage intersection is created. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

private def dualWeaken4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K K' : Set M} (g : CInfFramedSphere M K') (h : K ⊆ K') : CInfFramedSphere M K where
  framing := g.framing
  disjoint_K := g.disjoint_K.mono_right h
  locally_injective := g.locally_injective
  extMap := g.extMap
  contMDiff_extMap := g.contMDiff_extMap
  extMap_eq := g.extMap_eq

/-- Tube one simple root-core crossing of a regular framed disc into
the actual V3 geometric transverse sphere. The guide disk is in the
strict punctured base, with its literal product coordinates (the
guide construction provides this). All other root-core intersections
are retained, all newly inserted core pieces miss every higher
thickening, and the entire framing is supported in the old moving
disc, the controlled root thickening and the actual dual framing.
This does not claim full-normal-fibre avoidance of the original
root thickening: the new core avoids it only at its zero section. -/
theorem P1BGeometricHandoffV3.exists_tube_rootCoreCrossing_withRetention
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    {b_F b_D : FramedDiskBoundary M OG.obstacleW}
    (F : SmoothCap4D b_F) (D : SmoothCap4D b_D)
    (f : Euc2 → Euc2) (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hf : ∀ u ∈ ClosedD2, f u ∈ strictRootPuncturedBase (G_W k).stage1.toThickened.genus)
    (hFmap : ∀ p : StandardHandle, F.disc.framing p =
      (G_W k).stage1.baseMap (euc2ProdToEuc4 (f p.1.1,ν • p.2.1)))
    (hF_inj : Injective F.disc.framing)
    {a c y : Euc2} (ha : a ∈ OpenD2) (hc : c ∈ OpenD2) (hy : y ∈ OpenD2)
    (hac : a ≠ c) (hHit : f c = Q.hitBase k)
    (hDF : discCoreMap4D D.disc y = discCoreMap4D F.disc a)
    (hDF_tr : manifoldTransverseSign4D P.orient (discCoreMap4D D.disc) (discCoreMap4D F.disc) y a ≠ 0)
    (hFg_tr : manifoldTransverseSign4D P.orient (discCoreMap4D F.disc)
      (sphereLocalCoreMap4D (Q.dual k) (Q.hitSphere k)) c (sphereLocalCoord4D (Q.hitSphere k)) ≠ 0)
    (hEnd : discCoreMap4D F.disc c ∉ range D.disc.core)
    (hSingle : ∀ x : ClosedD2, D.disc.core x = discCoreMap4D D.disc y → x.1 = y)
    (hGuideFin : {u : ClosedD2 | F.disc.core u ∈ range D.disc.core}.Finite)
    (hRootFin : {u : ClosedD2 | D.disc.core u ∈ (G_W k).stage1.toThickened.coreSurface}.Finite) :
    ∃ D' : CInfFramedDisc b_D,
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      range D'.framing ⊆ range D.disc.framing ∪ (G_W k).stage1.toThickened.thickening ∪
        range (Q.dual k).framing ∧
      range D'.core ∩ (G_W k).stage1.toThickened.coreSurface =
        (range D.disc.core ∩ (G_W k).stage1.toThickened.coreSurface) \ {discCoreMap4D D.disc y} ∧
      (∀ j, range D'.core ∩ ((G_W k).stage2A j).toThickened.thickening ⊆ range D.disc.core) ∧
      (∀ j, range D'.core ∩ ((G_W k).stage2B j).toThickened.thickening ⊆ range D.disc.core) ∧
      D'.framing '' handleInterior ⊆ D.disc.framing '' handleInterior ∪
        (G_W k).stage1.toThickened.thickening ∪ range (Q.dual k).framing ∧
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
        (∀ u : ClosedD2, ρ₀ ≤ ‖u.1-y‖ → D'.core u = D.disc.core u) ∧
        (∀ u : ClosedD2, ‖u.1-y‖ < ρ₀ →
          D'.core u ∉ (G_W k).stage1.toThickened.coreSurface) ∧
        (∀ u : ClosedD2, D'.core u ∈ (G_W k).stage1.toThickened.coreSurface → ρ₀ < ‖u.1-y‖) := by
  classical
  let S := (G_W k).stage1
  let R := S.toThickened.coreSurface
  let g := dualWeaken4D (Q.dual k) (show OG.obstacleW ⊆ OG.obstacleWExt from subset_union_left)
  have hg_reg : ∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (w,v)) ∘ sphereLocalFramedMap4D g w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))) := Q.dual_regular k
  have hs (u : ClosedD2) : F.disc.core u = S.baseMap (euc2ProdToEuc4 (f u.1,0)) := by
    change F.disc.framing (u,⟨0,mem_closedBall_self zero_le_one⟩) = _
    rw [hFmap]
    simp [S]
  have hFroot (u : ClosedD2) : F.disc.core u ∈ R := by
    rw [hs]
    exact ((G_W k).strictBase_core_and_higher (hf u.1 u.2)
      ⟨0,mem_closedBall_self zero_le_one⟩).2.1.mpr rfl
  have hFcoreInj : Injective F.disc.core := by
    intro u v h
    exact congrArg Prod.fst (hF_inj h)
  have hFarg (u : Euc2) (hu : u ∈ ClosedD2) :
      discCoreMap4D F.disc u = F.disc.core ⟨u,hu⟩ := discCoreMap4D_eq_core F.disc ⟨u,hu⟩
  have hcC : c ∈ ClosedD2 := ball_subset_closedBall hc
  have haC : a ∈ ClosedD2 := ball_subset_closedBall ha
  have hyC : y ∈ ClosedD2 := ball_subset_closedBall hy
  have hgF : g.core (Q.hitSphere k) = discCoreMap4D F.disc c := by
    rw [hFarg c hcC,hs,hHit]
    exact (Q.hit_eq k).symm
  let Z : Set Euc2 := (Subtype.val '' {u : ClosedD2 | F.disc.core u ∈ range D.disc.core}) \ {a}
  have hZ : Z.Finite := (hGuideFin.image Subtype.val).subset sdiff_subset
  have haZ : a ∉ Z := fun h => h.2 rfl
  have hcZ : c ∉ Z := by
    rintro ⟨⟨u,hu,he⟩,_⟩
    have hu' : u = ⟨c,hcC⟩ := Subtype.ext he
    rw [hu'] at hu
    change F.disc.core ⟨c,hcC⟩ ∈ range D.disc.core at hu
    rw [← hFarg c hcC] at hu
    exact hEnd hu
  have hFarc : ∀ x₁ x₂ : Euc2, x₁ ∈ OpenD2 \ Z → x₂ ∈ OpenD2 \ Z →
      discCoreMap4D F.disc x₁ = discCoreMap4D F.disc x₂ → x₁ = x₂ := by
    intro u v hu hv he
    rw [hFarg u (ball_subset_closedBall hu.1),hFarg v (ball_subset_closedBall hv.1)] at he
    exact congrArg Subtype.val (hFcoreInj he)
  have hFself : ∀ u ∈ OpenD2 \ Z, ∀ v : ClosedD2,
      F.disc.core v = discCoreMap4D F.disc u → v.1 = u := by
    intro u hu v he
    rw [hFarg u (ball_subset_closedBall hu.1)] at he
    exact congrArg Subtype.val (hFcoreInj he)
  have hDAvoid : ∀ u : ClosedD2, D.disc.core u ∈ discCoreMap4D F.disc '' (OpenD2 \ Z) → u.1 = y := by
    rintro u ⟨x,hx,he⟩
    have hxC : x ∈ ClosedD2 := ball_subset_closedBall hx.1
    have hxBad : x ∈ Subtype.val '' {u : ClosedD2 | F.disc.core u ∈ range D.disc.core} :=
      ⟨⟨x,hxC⟩,⟨u,he.symm.trans (hFarg x hxC)⟩,rfl⟩
    have hxa : x = a := by
      by_contra hne
      exact hx.2 ⟨hxBad,hne⟩
    exact hSingle u (he.symm.trans (hxa ▸ hDF.symm))
  have hgOnly : ∀ w : SphereS2, g.core w ∈ discCoreMap4D F.disc '' (OpenD2 \ Z) → w = Q.hitSphere k := by
    rintro w ⟨u,hu,he⟩
    have huC := ball_subset_closedBall hu.1
    apply Q.hit_preimage_unique k
    change g.core w ∈ R
    rw [← he,hFarg u huC]
    exact hFroot ⟨u,huC⟩
  let Bad : Set Euc2 := (Subtype.val '' {u : ClosedD2 | D.disc.core u ∈ R}) \ {y}
  have hBad : Bad.Finite := (hRootFin.image Subtype.val).subset sdiff_subset
  have hyBad : y ∉ Bad := fun h => h.2 rfl
  obtain ⟨ρcap,hρcap,hρcapBad⟩ := exists_pos_radius_avoiding_finset y hBad hyBad
  obtain ⟨D',ρ₀,r_in,r_out,flip_b,K_arc,U,hρ₀,hρ₀cap,hρdisk,hrin,hrio,hrout,hKc,hKsub,
    haK,hcK,hU,_,hreg,hret,hinner,hinj,hneck,_,_,_,hFr,hFrin⟩ :=
    disc_tube_along_guiding_arc_4d P.orient F.disc F.bij_fderiv D.disc D.bij_fderiv g hg_reg
      ha hc hac hZ haZ hcZ hy hDF hDF_tr (Q.hitSphere k) hgF hFg_tr hFarc
      (fun u hu v he => Or.inl (hFself u hu v he)) (Or.inl hDAvoid) hgOnly
      (C_avoid := ∅) isCompact_empty (by simp)
      (r_tube_max := 1) zero_lt_one hρcap
  have hrout1 : r_out ≤ 1 := hrout.trans (min_le_left _ _)
  have hGuideMap (u v : Euc2) (hu : u ∈ ClosedD2) (hv : v ∈ ClosedD2) :
      F.disc.extMap (euc2ProdToEuc4 (u,v)) =
        S.baseMap (euc2ProdToEuc4 (f u,ν•v)) := by
    let p : StandardHandle := (⟨u,hu⟩,⟨v,hv⟩)
    exact (F.disc.extMap_eq p).trans (hFmap p)
  have hvScaled (v : Euc2) (hv : v ∈ ClosedD2) : ν•v ∈ ClosedD2 := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hν]
    calc ν * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hν1 (norm_nonneg _)
      _ ≤ 1 := by simpa using mem_closedBall_zero_iff.mp hv
  have hUS : U ⊆ S.toThickened.thickening := by
    intro x hx
    obtain ⟨_,⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩,rfl⟩ := hU hx
    have huC : u ∈ ClosedD2 := ball_subset_closedBall (hKsub hu).1
    have hvC : v ∈ ClosedD2 := mem_closedBall_zero_iff.mpr
      (le_of_lt (lt_of_lt_of_le (mem_ball_zero_iff.mp hv) hrout1))
    rw [hGuideMap u v huC hvC]
    exact ((G_W k).strictBase_core_and_higher (hf u huC) ⟨ν•v,hvScaled v hvC⟩).1
  have hNew (u : ClosedD2) (hu : ‖u.1-y‖ < ρ₀) :
      D'.core u ∉ R ∧
      (∀ j, D'.core u ∉ ((G_W k).stage2A j).toThickened.thickening) ∧
      (∀ j, D'.core u ∉ ((G_W k).stage2B j).toThickened.thickening) := by
    by_cases hi : ‖u.1-y‖ < 1/2*ρ₀
    · rw [hinner u hi]
      let w : SphereS2 := ⟨sphereReflectTo (Q.hitSphere k) (sphereS2HemisphereMinus
        (flipEuc2 flip_b ((ρ₀/2)⁻¹ • (ρ₀⁻¹ • (u.1-y))))),
        sphereReflectTo_mem_sphere _ (sphereS2HemisphereMinus_mem_sphere _)⟩
      have hne : w ≠ Q.hitSphere k := by
        exact zone3SphereParam_ne_pole (Q.hitSphere k) y flip_b ρ₀ u.1
      have hfr : g.core w ∈ range (Q.dual k).framing :=
        ⟨(w,⟨0,mem_closedBall_self zero_le_one⟩),rfl⟩
      refine ⟨fun h => hne (Q.hit_preimage_unique k w h),
        fun j h => Set.disjoint_left.mp (Q.dual_higherA_clear k j) hfr h,
        fun j h => Set.disjoint_left.mp (Q.dual_higherB_clear k j) hfr h⟩
    · obtain ⟨uF,huF,v,hvlo,hvhi,he⟩ := hneck u (le_of_not_gt hi) hu
      have huC : uF ∈ ClosedD2 := ball_subset_closedBall (hKsub huF).1
      have hvC : v ∈ ClosedD2 := mem_closedBall_zero_iff.mpr
        (le_of_lt (lt_of_lt_of_le hvhi hrout1))
      have hvne : ν•v ≠ 0 := smul_ne_zero hν.ne'
        (norm_pos_iff.mp (hrin.trans hvlo))
      rw [he,hGuideMap uF v huC hvC]
      have hh := (G_W k).strictBase_core_and_higher (hf uF huC) ⟨ν•v,hvScaled v hvC⟩
      exact ⟨fun h => hvne (hh.2.1.mp h),hh.2.2.1,hh.2.2.2⟩
  have hRemain (u : ClosedD2) (huR : D'.core u ∈ R) : ρ₀ < ‖u.1-y‖ := by
    have hu : ρ₀ ≤ ‖u.1-y‖ := le_of_not_gt (fun h => (hNew u h).1 huR)
    have hOld : D.disc.core u ∈ R := (hret u hu) ▸ huR
    have huy : u.1 ≠ y := by
      intro he
      rw [he,sub_self,norm_zero] at hu
      linarith
    have hB : u.1 ∈ Bad := ⟨⟨u,hOld,rfl⟩,huy⟩
    exact lt_of_le_of_lt hρ₀cap (by simpa only [dist_eq_norm] using hρcapBad u.1 hB)
  refine ⟨D',hreg,?_,?_,fun j => ?_,fun j => ?_,?_,⟨ρ₀,hρ₀,hret,fun u hu => (hNew u hu).1,hRemain⟩⟩
  · exact hFr.trans (union_subset (union_subset (subset_union_left.trans subset_union_left)
      (hUS.trans (subset_union_right.trans subset_union_left))) subset_union_right)
  · ext x
    constructor
    · rintro ⟨⟨u,rfl⟩,huR⟩
      have hu : ρ₀ ≤ ‖u.1-y‖ := le_of_not_gt (fun h => (hNew u h).1 huR)
      refine ⟨⟨⟨u,(hret u hu).symm⟩,huR⟩,?_⟩
      intro hEq
      have hu' : u.1 = y := hSingle u ((hret u hu).symm.trans hEq)
      rw [hu',sub_self,norm_zero] at hu
      linarith
    · rintro ⟨⟨⟨u,rfl⟩,huR⟩,hne⟩
      have huy : u.1 ≠ y := by
        intro he
        apply hne
        rw [← discCoreMap4D_eq_core,he]
        exact mem_singleton _
      have hB : u.1 ∈ Bad := ⟨⟨u,huR,rfl⟩,huy⟩
      have hbound := hρcapBad u.1 hB
      rw [dist_eq_norm] at hbound
      exact ⟨⟨u,hret u (hρ₀cap.trans hbound.le)⟩,huR⟩
  · rintro _ ⟨⟨u,rfl⟩,hu⟩
    have hh : ρ₀ ≤ ‖u.1-y‖ := le_of_not_gt (fun h => (hNew u h).2.1 j hu)
    exact ⟨u,(hret u hh).symm⟩
  · rintro _ ⟨⟨u,rfl⟩,hu⟩
    have hh : ρ₀ ≤ ‖u.1-y‖ := le_of_not_gt (fun h => (hNew u h).2.2 j hu)
    exact ⟨u,(hret u hh).symm⟩

  · exact hFrin.trans (union_subset (union_subset (subset_union_left.trans subset_union_left)
      (hUS.trans (subset_union_right.trans subset_union_left))) subset_union_right)

/-- The core-only consequence of the stronger relative tubing theorem. -/
theorem P1BGeometricHandoffV3.exists_tube_rootCoreCrossing
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    {b_F b_D : FramedDiskBoundary M OG.obstacleW}
    (F : SmoothCap4D b_F) (D : SmoothCap4D b_D)
    (f : Euc2 → Euc2) (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hf : ∀ u ∈ ClosedD2, f u ∈ strictRootPuncturedBase (G_W k).stage1.toThickened.genus)
    (hFmap : ∀ p : StandardHandle, F.disc.framing p =
      (G_W k).stage1.baseMap (euc2ProdToEuc4 (f p.1.1,ν • p.2.1)))
    (hF_inj : Injective F.disc.framing)
    {a c y : Euc2} (ha : a ∈ OpenD2) (hc : c ∈ OpenD2) (hy : y ∈ OpenD2)
    (hac : a ≠ c) (hHit : f c = Q.hitBase k)
    (hDF : discCoreMap4D D.disc y = discCoreMap4D F.disc a)
    (hDF_tr : manifoldTransverseSign4D P.orient (discCoreMap4D D.disc) (discCoreMap4D F.disc) y a ≠ 0)
    (hFg_tr : manifoldTransverseSign4D P.orient (discCoreMap4D F.disc)
      (sphereLocalCoreMap4D (Q.dual k) (Q.hitSphere k)) c (sphereLocalCoord4D (Q.hitSphere k)) ≠ 0)
    (hEnd : discCoreMap4D F.disc c ∉ range D.disc.core)
    (hSingle : ∀ x : ClosedD2, D.disc.core x = discCoreMap4D D.disc y → x.1 = y)
    (hGuideFin : {u : ClosedD2 | F.disc.core u ∈ range D.disc.core}.Finite)
    (hRootFin : {u : ClosedD2 | D.disc.core u ∈ (G_W k).stage1.toThickened.coreSurface}.Finite) :
    ∃ D' : CInfFramedDisc b_D,
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      range D'.framing ⊆ range D.disc.framing ∪ (G_W k).stage1.toThickened.thickening ∪
        range (Q.dual k).framing ∧
      range D'.core ∩ (G_W k).stage1.toThickened.coreSurface =
        (range D.disc.core ∩ (G_W k).stage1.toThickened.coreSurface) \ {discCoreMap4D D.disc y} ∧
      (∀ j, range D'.core ∩ ((G_W k).stage2A j).toThickened.thickening ⊆ range D.disc.core) ∧
      (∀ j, range D'.core ∩ ((G_W k).stage2B j).toThickened.thickening ⊆ range D.disc.core) := by
  obtain ⟨D',hreg,hFr,hRoot,hA,hB,_,_⟩ :=
    Q.exists_tube_rootCoreCrossing_withRetention k F D f ν hν hν1 hf hFmap hF_inj
      ha hc hy hac hHit hDF hDF_tr hFg_tr hEnd hSingle hGuideFin hRootFin
  exact ⟨D',hreg,hFr,hRoot,hA,hB⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.P1BGeometricHandoffV3.exists_tube_rootCoreCrossing

#print axioms Poincare4DModern.Core.P1BGeometricHandoffV3.exists_tube_rootCoreCrossing_withRetention
