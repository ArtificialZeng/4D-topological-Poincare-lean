import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_FingerMoveDualsPart2_5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_MiddleLevelLoopFilling5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_CollarSpinTwistBuild5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Scale-independent geometric inputs and their controlled Step 3 assembly.
These inputs are residual data, not a construction of the finger moves or Whitney collars. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContinuousMap ContDiff Manifold BigOperators

/-- The unscaled collar and geometric-dual data; the constant control map in the
collar is only a way to record its geometric fields, not the desired proper control map.
All three families must have uniformly bounded diameter in the original slab radius. -/
structure Step3UnscaledGeometry5D
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (base : M → ℝ) {ι κ χ : Type}
    (belt : ι → AnnularCInfFramedSphere M ∅)
    (att : κ → AnnularCInfFramedSphere M ∅)
    (perm : ι ≃ κ) (p : ι → M) (pairX : χ → ι) (pairY : χ → κ) where
  C : SmoothOuterCollarSystem (fun _ : M => (0 : HalfLine))
    (ControlRadius.const 1 (by norm_num)) ι κ χ belt att perm p pairX pairY
  dual : ι ⊕ κ → AnnularCInfFramedSphere M ∅
  s_dual : ι ⊕ κ → SphereS2
  pole : ι ⊕ κ → SphereS2
  hit : ∀ i, (SmoothOuterCollarSystem.sph belt att i).core (s_dual i) = (dual i).core (pole i)
  hit_out : ∀ i, (SmoothOuterCollarSystem.sph belt att i).core (s_dual i) ∉
    (⋃ j ∈ ({j : ι ⊕ κ | j ≠ i} : Set (ι ⊕ κ)),
      Set.range (SmoothOuterCollarSystem.sph belt att j).core) ∪
      ⋃ k : χ, closure (C.φ k '' whitneyModelOuterThickOpen)
  unique_hit : ∀ (i : ι ⊕ κ) (x : SphereS2),
    (dual i).core x ∈
      ((⋃ j, Set.range (SmoothOuterCollarSystem.sph belt att j).core) ∪
        (⋃ k, C.φ k '' whitneyModelOuterThickOpen)) → x = pole i
  transverse : ∀ i : ι ⊕ κ, IsManifoldTransverseAt 4
    (fun u : Euc 2 => (SmoothOuterCollarSystem.sph belt att i).extMap
      (sphereReflectTo (s_dual i) (sphereS2HemispherePlus u), 0))
    (fun v : Euc 2 => (dual i).extMap
      (sphereReflectTo (pole i) (sphereS2HemispherePlus v), 0)) 0 0
  B : ℝ
  collar_spread : ∀ k x, x ∈ C.φ k '' whitneyModelOuterThickOpen →
    ∀ y, y ∈ C.φ k '' whitneyModelOuterThickOpen → |base x - base y| ≤ B
  sphere_spread : ∀ i x, x ∈ Set.range (SmoothOuterCollarSystem.sph belt att i).framing →
    ∀ y, y ∈ Set.range (SmoothOuterCollarSystem.sph belt att i).framing → |base x - base y| ≤ B
  dual_spread : ∀ i x, x ∈ Set.range (dual i).framing →
    ∀ y, y ∈ Set.range (dual i).framing → |base x - base y| ≤ B

/-- After rescaling, instantiate the two simultaneous collar/dual systems and twist the
Whitney collars to be spin compatible. The twist *shrinks* the thick image, so the
given dual avoidance remains valid. -/
theorem Step3UnscaledGeometry5D.assemble
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {base : M → ℝ} {ι κ χ : Type}
    {belt : ι → AnnularCInfFramedSphere M ∅}
    {att : κ → AnnularCInfFramedSphere M ∅}
    {perm : ι ≃ κ} {p : ι → M} {pairX : χ → ι} {pairY : χ → κ}
    (J : Step3UnscaledGeometry5D base belt att perm p pairX pairY)
    (hSP : IsSmoothStablyParallelizable4D M)
    {r : M → HalfLine} (hr : Continuous r) (δ_det : ControlRadius)
    (hpair : ∀ x y, |base x - base y| ≤ J.B →
      dist (r x) (r y) < min (chainControlRadius δ_det 4 (by omega) (r x))
        (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r x)))
    (hsph_inj : ∀ i, Function.Injective (SmoothOuterCollarSystem.sph belt att i).core)
    (hsph_bij : ∀ (i : ι ⊕ κ) (s : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((SmoothOuterCollarSystem.sph belt att i).framing (s, v)) ∘
          annularSphereLocalFramedMap4D (SmoothOuterCollarSystem.sph belt att i) s)
          (euc2ProdToEuc4 (sphereLocalCoord4D s, v.1))))
    (hsph_lf : LocallyFinite (fun i => Set.range (SmoothOuterCollarSystem.sph belt att i).core))
    (hsph_inter_fin : ∀ i j, i ≠ j →
      (Set.range (SmoothOuterCollarSystem.sph belt att i).core ∩
        Set.range (SmoothOuterCollarSystem.sph belt att j).core).Finite) :
    ∃ (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det) ι κ χ belt att perm p pairX pairY)
      (S_sys : AnnularSphereCollarDualSystem r δ_det (ι ⊕ κ) χ)
      (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι ⊕ κ) χ),
      (∀ l : χ, HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
        (C.φ l '' whitneyModelOuterThickOpen)) ∧
      S_sys.sph = SmoothOuterCollarSystem.sph belt att ∧
      (∀ l : χ, S_sys.colCore l = C.φ l '' whitneyModelOuterCollar) ∧
      S_big.sph = SmoothOuterCollarSystem.sph belt att ∧
      (∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar) ∧
      (∀ k : χ, IsSpinCompatibleWhitneyCollar (C.φ k)) := by
  let C0 : SmoothOuterCollarSystem r (step3CollarRadius δ_det) ι κ χ belt att perm p pairX pairY :=
    { φ := J.C.φ
      φ_sm := J.C.φ_sm
      φ_open := J.C.φ_open
      φ_bij := J.C.φ_bij
      φ_pw := J.C.φ_pw
      φ_lf := J.C.φ_lf
      φ_small := fun k x hx y hy => (hpair x y (J.collar_spread k x hx y hy)).trans_le (min_le_right _ _)
      φ_disj_p := J.C.φ_disj_p
      φ_A_thick := J.C.φ_A_thick
      φ_B_thick := J.C.φ_B_thick
      φ_otherA_thick := J.C.φ_otherA_thick
      φ_otherB_thick := J.C.φ_otherB_thick
      excess_cover := J.C.excess_cover }
  obtain ⟨C, hSpin, hsub, _⟩ := exists_spinCompatible_outerCollarSystem_4d hSP C0
  have hφ : ∀ k : χ, HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
      (C.φ k '' whitneyModelOuterThickOpen) := fun k x hx y hy =>
    (hpair x y (J.collar_spread k x (hsub k hx) y (hsub k hy))).trans_le (min_le_left _ _)
  have hsmall : ∀ i, HasControlDiameter r
      (minControlRadius (chainControlRadius δ_det 4 (by omega))
        (chainControlRadius (step3CollarRadius δ_det) 4 (by omega)))
      (Set.range (SmoothOuterCollarSystem.sph belt att i).framing) :=
    fun i x hx y hy => hpair x y (J.sphere_spread i x hx y hy)
  have hdual_small : ∀ i, HasControlDiameter r
      (minControlRadius (chainControlRadius δ_det 4 (by omega))
        (chainControlRadius (step3CollarRadius δ_det) 4 (by omega)))
      (Set.range (J.dual i).framing) :=
    fun i x hx y hy => hpair x y (J.dual_spread i x hx y hy)
  have hhit_out : ∀ i, (SmoothOuterCollarSystem.sph belt att i).core (J.s_dual i) ∉
      (⋃ j ∈ ({j : ι ⊕ κ | j ≠ i} : Set (ι ⊕ κ)),
        Set.range (SmoothOuterCollarSystem.sph belt att j).core) ∪
        ⋃ k : χ, closure (C.φ k '' whitneyModelOuterThickOpen) := by
    intro i hi
    apply J.hit_out i
    exact (union_subset_union Subset.rfl (iUnion_mono fun k => closure_mono (hsub k))) hi
  have huniq : ∀ (i : ι ⊕ κ) (x : SphereS2),
      (J.dual i).core x ∈ ((⋃ j, Set.range (SmoothOuterCollarSystem.sph belt att j).core) ∪
        (⋃ k, C.φ k '' whitneyModelOuterThickOpen)) → x = J.pole i := by
    intro i x hx
    exact J.unique_hit i x ((union_subset_union Subset.rfl (iUnion_mono hsub)) hx)
  obtain ⟨S_sys, S_big, hs, hc, hbs, hbc⟩ :=
    exists_annularSphereCollarDualSystem_pair_of_geometricDuals hr δ_det C hφ hsph_inj
      hsph_bij hsmall hsph_lf hsph_inter_fin J.dual hdual_small J.s_dual J.pole
      J.hit hhit_out huniq J.transverse
  exact ⟨C, S_sys, S_big, hφ, hs, hc, hbs, hbc, hSpin⟩

end Poincare4DModern.Outer
