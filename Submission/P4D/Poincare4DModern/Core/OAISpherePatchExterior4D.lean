import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAIGeometricMeridianFilling4D
import Submission.P4D.Poincare4DModern.DiffTop.InvarianceOfDomain4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Retract the punctured sphere away from the open dual patch. This
strengthens the geometric meridian nullhomotopy to one supported in the
exterior of the patch, including its boundary. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold

/-- The boundary of an embedded disk in a sphere has a disk extension
avoiding the entire *open* embedded disk. Start with a punctured-sphere
filling, then project any portion in the punctured patch to its boundary.
Continuity is by closed pasting and invariance of domain. -/
theorem exists_spherePatchExteriorFill
    (ι : C(ClosedD2, SphereS2)) (hι : IsEmbedding ι) :
    ∃ F : C(ClosedD2, SphereS2),
      (∀ z : BoundaryS1, F (boundaryS1ToD2 z) = ι (boundaryS1ToD2 z)) ∧
      Disjoint (range F) (ι '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) := by
  classical
  let zeroD : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  let γ : C(BoundaryS1, SphereS2) := ι.comp ⟨boundaryS1ToD2, continuous_boundaryS1ToD2⟩
  have hγ (z : BoundaryS1) : γ z ≠ ι zeroD := by
    intro h
    have h' : z.1 = 0 := congrArg Subtype.val (hι.injective h)
    have hn := norm_eq_one_of_boundaryS1 z
    rw [h', norm_zero] at hn
    exact zero_ne_one hn
  obtain ⟨G,hG,hmiss⟩ := exists_puncturedSphere_meridianFill (ι zeroD) γ hγ
  let e : ClosedD2 ≃ₜ range ι := hι.toHomeomorph
  let O := ι '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}
  have hO_open : IsOpen O := by
    letI : Fact (Module.finrank ℝ Euc3 = 2 + 1) := ⟨by simp [Euc3]⟩
    let f : OpenD2 → SphereS2 := fun u => ι ⟨u.1, ball_subset_closedBall u.2⟩
    have hfcont : Continuous f := ι.continuous.comp (continuous_subtype_val.subtype_mk _)
    have hfinj : Injective f := fun x y h => Subtype.ext (congrArg (fun u : ClosedD2 => u.1) (hι.injective h))
    have hopen := (isOpenEmbedding_of_continuous_injective_manifold isOpen_ball hfcont hfinj).isOpen_range
    have heq : range f = O := by
      ext x
      constructor
      · rintro ⟨u,rfl⟩
        exact ⟨⟨u.1,ball_subset_closedBall u.2⟩,u.2,rfl⟩
      · rintro ⟨u,hu,rfl⟩
        exact ⟨⟨u.1,hu⟩,rfl⟩
    rwa [heq] at hopen
  let A := G ⁻¹' range ι
  let B := G ⁻¹' Oᶜ
  have hA : IsClosed A := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact (isCompact_range ι.continuous).isClosed.preimage G.continuous
  have hB : IsClosed B := hO_open.isClosed_compl.preimage G.continuous
  let q : A → ClosedD2 := fun x => e.symm ⟨G x.1,x.2⟩
  have hq : Continuous q := e.symm.continuous.comp
    ((G.continuous.comp continuous_subtype_val).subtype_mk _)
  have hq_eq (x : A) : ι (q x) = G x.1 :=
    congrArg Subtype.val (e.apply_symm_apply ⟨G x.1,x.2⟩)
  have hqne (x : A) : (q x : Euc2) ≠ 0 := by
    intro h
    have hq0 : q x = zeroD := Subtype.ext h
    exact hmiss x.1 ((hq_eq x).symm.trans (congrArg ι hq0))
  let rad : A → ClosedD2 := fun x => ⟨‖(q x : Euc2)‖⁻¹ • (q x : Euc2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hqne x))),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hqne x))]⟩
  have hradnorm (x : A) : ‖(rad x : Euc2)‖ = 1 := by
    change ‖‖(q x : Euc2)‖⁻¹ • (q x : Euc2)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hqne x))),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hqne x))]
  have hrad : Continuous rad :=
    (((continuous_subtype_val.comp hq).norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hqne x))).smul
      (continuous_subtype_val.comp hq)).subtype_mk _
  let f : ClosedD2 → SphereS2 := fun x => if hx : x ∈ A then ι (rad ⟨x,hx⟩) else G x
  have hfa : ContinuousOn f A := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : A.domRestrict f = ι ∘ rad := by
      funext x
      exact dif_pos x.2
    rw [heq]
    exact ι.continuous.comp hrad
  have hfB (x : ClosedD2) (hx : x ∈ B) : f x = G x := by
    by_cases ha : x ∈ A
    · have hout : (q ⟨x,ha⟩ : Euc2) ∉ OpenD2 := by
        intro h
        exact hx ⟨q ⟨x,ha⟩,h,hq_eq ⟨x,ha⟩⟩
      have hnorm : ‖(q ⟨x,ha⟩ : Euc2)‖ = 1 :=
        le_antisymm (norm_le_one_of_closedD2 _) (le_of_not_gt (fun h => hout (mem_ball_zero_iff.mpr h)))
      have heq : rad ⟨x,ha⟩ = q ⟨x,ha⟩ := by
        apply Subtype.ext
        change ‖(q ⟨x,ha⟩ : Euc2)‖⁻¹ • (q ⟨x,ha⟩ : Euc2) = (q ⟨x,ha⟩ : Euc2)
        rw [hnorm, inv_one, one_smul]
      simp only [f, dif_pos ha, heq]
      exact hq_eq ⟨x,ha⟩
    · exact dif_neg ha
  have hfb : ContinuousOn f B := G.continuous.continuousOn.congr hfB
  have hAB : A ∪ B = univ := by
    ext x
    constructor
    · intro _; trivial
    · intro _
      by_cases hx : x ∈ A
      · exact Or.inl hx
      · exact Or.inr (fun h => hx (image_subset_range ι _ h))
  have hfcont : Continuous f := continuousOn_univ.mp (hAB ▸ hfa.union_of_isClosed hfb hA hB)
  have hb_out (z : BoundaryS1) : ι (boundaryS1ToD2 z) ∉ O := by
    rintro ⟨u,hu,heq⟩
    have h' := hι.injective heq
    have hn : ‖(u : Euc2)‖ < 1 := mem_ball_zero_iff.mp hu
    rw [h'] at hn
    exact (lt_irrefl 1) (by simpa [boundaryS1ToD2, norm_eq_one_of_boundaryS1 z] using hn)
  refine ⟨⟨f,hfcont⟩,fun z => ?_,?_⟩
  · have hz : boundaryS1ToD2 z ∈ B := by
      change G (boundaryS1ToD2 z) ∉ O
      rw [hG z]
      exact hb_out z
    exact (hfB _ hz).trans (hG z)
  · rw [Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ hx
    change f x ∈ O at hx
    by_cases ha : x ∈ A
    · rw [show f x = ι (rad ⟨x,ha⟩) from dif_pos ha] at hx
      obtain ⟨u,hu,heq⟩ := hx
      have hu' : ‖(u : Euc2)‖ < 1 := mem_ball_zero_iff.mp hu
      rw [hι.injective heq, hradnorm] at hu'
      exact (lt_irrefl 1) hu'
    · rw [show f x = G x from dif_neg ha] at hx
      exact ha (image_subset_range ι _ hx)

/-- A geometric dual yields a meridian disk whose range meets the
entire root body, if at all, only on the prescribed boundary meridian.
In particular this uses the exact *closed-disk* product patch, not
just pointwise transversality. Other body/cap/collar avoidance and
control are retained. -/
theorem P1BGeometricHandoffV3.exists_rootMeridianExteriorFill
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ) :
    ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        (G_W k).stage1.baseMap (euc2ProdToEuc4 (Q.hitBase k, z.1))) ∧
      range D ⊆ interior (N₀ k) ∧
      Disjoint (range D) OG.obstacleWExt ∧
      range D ∩ (G_W k).toEmbeddedCappedGrope4D.bodyCarrier ⊆
        range (D ∘ boundaryS1ToD2) ∧
      (∀ j, Disjoint (range D) ((G_W k).stage2A j).toThickened.thickening) ∧
      (∀ j, Disjoint (range D) ((G_W k).stage2B j).toThickened.thickening) ∧
      (∀ l, k ≠ l → Disjoint (range D) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ l, Disjoint (range D) (G_W l).toEmbeddedCappedGrope4D.capsCarrier) ∧
      Disjoint (range D) (range (OG.outerCollar k).collarMap) := by
  obtain ⟨F,hF,havoid⟩ := exists_spherePatchExteriorFill (Q.patch k) (Q.patch_embedding k)
  let D : C(ClosedD2,M) := (Q.dual k).core.comp F
  have hs : range D ⊆ range (Q.dual k).framing := by
    rintro _ ⟨u,rfl⟩
    exact ⟨(F u,⟨0,mem_closedBall_self zero_le_one⟩),rfl⟩
  refine ⟨D,?_,hs.trans (Q.dual_sub k),(Q.dual k).disjoint_K.mono_left hs,?_,
    fun j => (Q.dual_higherA_clear k j).mono_left hs,
    fun j => (Q.dual_higherB_clear k j).mono_left hs,
    fun l h => (Q.dual_foreign_body_clear k l h).mono_left hs,
    fun l => (Q.dual_caps_clear k l).mono_left hs,
    (Q.dual_protected_collar_clear k).mono_left hs⟩
  · intro z
    change (Q.dual k).core (F (boundaryS1ToD2 z)) = _
    rw [hF z]
    change (Q.dual k).framing (Q.patch k (boundaryS1ToD2 z), ⟨0, _⟩) = _
    rw [Q.product_patch]
    simp [boundaryS1ToD2]
  · rintro _ ⟨⟨x,rfl⟩,hx⟩
    have hp : F x ∈ range (Q.patch k) := by
      by_contra hn
      exact (Set.disjoint_left.mp (Q.dual_outside_patch_clear k))
        ⟨(F x,⟨0,mem_closedBall_self zero_le_one⟩),hn,rfl⟩ hx
    obtain ⟨u,hu⟩ := hp
    have hn : ¬ (u : Euc2) ∈ OpenD2 := by
      intro hm
      exact (Set.disjoint_left.mp havoid) ⟨x,rfl⟩ ⟨u,hm,hu⟩
    have hn1 : ‖(u : Euc2)‖ = 1 :=
      le_antisymm (norm_le_one_of_closedD2 u) (le_of_not_gt (fun h => hn (mem_ball_zero_iff.mpr h)))
    let z : BoundaryS1 := ⟨u.1,mem_sphere_zero_iff_norm.mpr hn1⟩
    have hz : boundaryS1ToD2 z = u := Subtype.ext rfl
    refine ⟨z,?_⟩
    change (Q.dual k).core (F (boundaryS1ToD2 z)) = (Q.dual k).core (F x)
    rw [hF z,hz,hu]

/-- The same exterior construction holds *simultaneously* on the entire
normal disk bundle of the transverse sphere. The prescribed meridians
run through the whole root base patch. The image of each slice, and
indeed the union of slices, meets the grope body only on its attaching
meridian bundle. No claim of pairwise disjoint interiors is made for
these parallel copies of an immersed sphere. -/
theorem P1BGeometricHandoffV3.exists_parallelMeridianExteriorFills
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ) :
    ∃ H : C(ClosedD2 × ClosedD2, M),
      (∀ (z : BoundaryS1) (v : ClosedD2),
        H (boundaryS1ToD2 z,v) =
          (G_W k).stage1.baseMap
            (euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • v.1,z.1))) ∧
      range H ⊆ interior (N₀ k) ∧
      Disjoint (range H) OG.obstacleWExt ∧
      (∀ v : ClosedD2,
        range (fun u : ClosedD2 => H (u,v)) ∩ (G_W k).toEmbeddedCappedGrope4D.bodyCarrier ⊆
          range (fun z : BoundaryS1 => H (boundaryS1ToD2 z,v))) ∧
      (∀ j, Disjoint (range H) ((G_W k).stage2A j).toThickened.thickening) ∧
      (∀ j, Disjoint (range H) ((G_W k).stage2B j).toThickened.thickening) ∧
      (∀ l, k ≠ l → Disjoint (range H) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ l, Disjoint (range H) (G_W l).toEmbeddedCappedGrope4D.capsCarrier) ∧
      Disjoint (range H) (range (OG.outerCollar k).collarMap) := by
  obtain ⟨F,hF,havoid⟩ := exists_spherePatchExteriorFill (Q.patch k) (Q.patch_embedding k)
  let H : C(ClosedD2 × ClosedD2,M) :=
    (Q.dual k).framing.comp ⟨fun p => (F p.1,p.2),
      (F.continuous.comp continuous_fst).prodMk continuous_snd⟩
  have hs : range H ⊆ range (Q.dual k).framing := by
    rintro _ ⟨p,rfl⟩
    exact ⟨(F p.1,p.2),rfl⟩
  refine ⟨H,?_,hs.trans (Q.dual_sub k),(Q.dual k).disjoint_K.mono_left hs,?_,
    fun j => (Q.dual_higherA_clear k j).mono_left hs,
    fun j => (Q.dual_higherB_clear k j).mono_left hs,
    fun l h => (Q.dual_foreign_body_clear k l h).mono_left hs,
    fun l => (Q.dual_caps_clear k l).mono_left hs,
    (Q.dual_protected_collar_clear k).mono_left hs⟩
  · intro z v
    change (Q.dual k).framing (F (boundaryS1ToD2 z),v) = _
    rw [hF z,Q.product_patch]
    rfl
  · intro v
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    have hp : F x ∈ range (Q.patch k) := by
      by_contra hn
      exact (Set.disjoint_left.mp (Q.dual_outside_patch_clear k)) ⟨(F x,v),hn,rfl⟩ hx
    obtain ⟨u,hu⟩ := hp
    have hn : ¬ (u : Euc2) ∈ OpenD2 := by
      intro hm
      exact (Set.disjoint_left.mp havoid) ⟨x,rfl⟩ ⟨u,hm,hu⟩
    have hn1 : ‖(u : Euc2)‖ = 1 :=
      le_antisymm (norm_le_one_of_closedD2 u) (le_of_not_gt (fun h => hn (mem_ball_zero_iff.mpr h)))
    let z : BoundaryS1 := ⟨u.1,mem_sphere_zero_iff_norm.mpr hn1⟩
    have hz : boundaryS1ToD2 z = u := Subtype.ext rfl
    refine ⟨z,?_⟩
    change (Q.dual k).framing (F (boundaryS1ToD2 z),v) = (Q.dual k).framing (F x,v)
    rw [hF z,hz,hu]

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_spherePatchExteriorFill

#print axioms Poincare4DModern.Core.P1BGeometricHandoffV3.exists_rootMeridianExteriorFill

#print axioms Poincare4DModern.Core.P1BGeometricHandoffV3.exists_parallelMeridianExteriorFills
