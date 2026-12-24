import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SpherePatch4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3OrientedStripCollars4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SupportedSignedEdits4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The actual spherical moving strip is a global smooth coordinate
change on the punctured sphere. Local signed pairs arising in the
Whitney model transport to fixed source labels on the actual framed
sphere, with one constant orientation factor for the entire strip. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Selected
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S)

/-- Explicit inverse of the actual sphere strip (no implicit inverse
outside the original guide rectangle). -/
def Stage3MixedWhitneyArcs.sphereStripInv (k : D.κ) (q : Euc 2) : Euc 2 :=
  let a := (D.sphereMap k).symm ((D.sphereRadius k)⁻¹ • q)
  WithLp.toLp 2 ![a 1 - D.sphereY k,4 * a 0]

theorem Stage3MixedWhitneyArcs.sphereStripInv_left (k : D.κ) :
    LeftInverse (D.sphereStripInv k) (D.sphereStripBase k) := by
  intro q
  unfold Stage3MixedWhitneyArcs.sphereStripInv Stage3MixedWhitneyArcs.sphereStripBase
  rw [smul_smul,inv_mul_cancel₀ (D.sphereRadius_pos k).ne',one_smul,
    (D.sphereMap k).symm_apply_apply]
  ext j; fin_cases j <;> simp [stage3ArcAffine] <;> ring

theorem Stage3MixedWhitneyArcs.sphereStripInv_right (k : D.κ) :
    RightInverse (D.sphereStripInv k) (D.sphereStripBase k) := by
  intro q
  let a := (D.sphereMap k).symm ((D.sphereRadius k)⁻¹ • q)
  have he : stage3ArcAffine (D.sphereY k) true (D.sphereStripInv k q) = a := by
    ext j
    fin_cases j <;> simp [Stage3MixedWhitneyArcs.sphereStripInv,stage3ArcAffine,a] <;> ring
  unfold Stage3MixedWhitneyArcs.sphereStripBase
  rw [he]
  dsimp only [a]
  rw [(D.sphereMap k).apply_symm_apply,smul_smul,mul_inv_cancel₀ (D.sphereRadius_pos k).ne',one_smul]

theorem Stage3MixedWhitneyArcs.sphereStripInv_smooth (k : D.κ) :
    ContDiff ℝ ∞ (D.sphereStripInv k) := by
  let a : Euc 2 → Euc 2 := (D.sphereMap k).symm ∘ (fun q => (D.sphereRadius k)⁻¹ • q)
  have ha : ContDiff ℝ ∞ a := (D.sphereInverseSmooth k).comp (contDiff_id.const_smul _)
  change ContDiff ℝ ∞ (fun q : Euc 2 => (WithLp.toLp 2 ![a q 1 - D.sphereY k,4 * a q 0] : Euc 2))
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j => ?_)
  fin_cases j
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp ha).sub contDiff_const
  · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp ha)

/-- The strip has the exact form required by the genuine sphere patch
replacement theorem. -/
def Stage3MixedWhitneyArcs.sphereStripHomeomorph (k : D.κ) : Euc 2 ≃ₜ Euc 2 where
  toFun := D.sphereStripBase k
  invFun := D.sphereStripInv k
  left_inv := D.sphereStripInv_left k
  right_inv := D.sphereStripInv_right k
  continuous_toFun := (D.sphereStripBase_regular k).1.continuous
  continuous_invFun := (D.sphereStripInv_smooth k).continuous

/-- Actual moving map in this strip for any CURRENT sphere G, not only
the initial input. This is smooth globally and regular on the full
closed normal disk, so the previous move does not require preserving
the old normal framing width. -/
def Stage3MixedWhitneyArcs.currentSphereStrip (k : D.κ) (G : CInfFramedSphere M K) (z : Euc4) : M :=
  G.extMap (sphereReflectTo (D.sphereNorth k)
    (sphereS2HemispherePlus (D.sphereStripBase k (euc4ToEuc2Prod z).1)),
      (euc4ToEuc2Prod z).2)

theorem Stage3MixedWhitneyArcs.currentSphereStrip_regular
    (k : D.κ) (G : CInfFramedSphere M K)
    (hG : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (x,v)) ∘ sphereLocalFramedMap4D G x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x,v.1)))) :
    ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (D.currentSphereStrip k G) ∧
      ∀ z : Euc4, ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D.currentSphereStrip k G z) ∘ D.currentSphereStrip k G) z) := by
  have hr := stage3_sphere_strip_regular G hG (D.sphereNorth k) false
    (D.sphereStripBase k) (D.sphereStripBase_regular k).1 (D.sphereStripBase_regular k).2
  have he : flipEuc2 false = id := by funext q; ext j; fin_cases j <;> simp [flipEuc2]
  refine ⟨?_,?_⟩
  · unfold Stage3MixedWhitneyArcs.currentSphereStrip
    exact (by simpa only [he,id_eq] using hr.1)
  · intro z hz
    have h := hr.2 (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 hz
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at h
    unfold Stage3MixedWhitneyArcs.currentSphereStrip
    exact (by simpa only [he,id_eq] using h)

end Selected

section Signs
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
 [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M}

/-- The exact source label of a point in a spherical patch chart. -/
def p1aSphereStripSource (n : SphereS2) (φ : Euc 2 → Euc 2) (p : Euc 2) : SphereS2 :=
  ⟨sphereReflectTo n (sphereS2HemispherePlus (φ p)),
    sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩

theorem p1aSphereStripSource_injective (n : SphereS2) {φ : Euc 2 → Euc 2}
    (hinj : Function.Injective φ) : Function.Injective (p1aSphereStripSource n φ) := by
  intro x y h
  apply hinj
  apply sphereS2HemispherePlus_injective
  have he := congrArg (fun u : SphereS2 => sphereReflectTo n u.1) h
  simpa only [p1aSphereStripSource,sphereReflectTo_involutive] using he

/-- The two-dimensional orientation factor is constant over the actual
moving source chart, even for the moved sphere. Thus it cannot change
the balance of a positive/negative pair produced by the two-scale move. -/
theorem p1a_sphere_patch_constant_sign
    (orient : SmoothOrientation4D M) (G : CInfFramedSphere M K)
    (n : SphereS2) (φ : Euc 2 → Euc 2)
    (hφ : ContDiff ℝ ∞ φ) (hφbij : ∀ p, Function.Bijective (fderiv ℝ φ p))
    {A : Set (Euc 2)} (hA : IsOpen A)
    (f : Euc 2 → M) (hEq : ∀ p ∈ A, f p = G.core (p1aSphereStripSource n φ p)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ p ∈ A, ∀ (β : Euc 2 → M) (q : Euc 2), f p = β q →
        manifoldTransverseSign4D orient f β p q =
        ε * manifoldTransverseSign4D orient
          (sphereLocalCoreMap4D G (p1aSphereStripSource n φ p)) β
          (sphereLocalCoord4D (p1aSphereStripSource n φ p)) q := by
  obtain ⟨εφ,hεφ,hεφeq⟩ := stage3_const_sign_of_regular_plane_map φ hφ hφbij
  obtain ⟨εn,hεn,hεneq⟩ := stage3_sphere_plus_constant_sign n
  refine ⟨εφ*εn,by rcases hεφ with h|h <;> rcases hεn with h'|h' <;> simp [h,h'],?_⟩
  intro p hp β q h
  let B : Euc 2 → M := fun t => G.extMap (sphereReflectTo n (sphereS2HemispherePlus t),0)
  have hB : ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ B :=
    G.contMDiff_extMap.comp
      (((contDiff_sphereReflectTo n).comp contDiff_sphereS2HemispherePlus).prodMk
        contDiff_const).contMDiff
  have hev : f =ᶠ[𝓝 p] B ∘ φ := by
    filter_upwards [hA.mem_nhds hp] with t ht
    exact (hEq t ht).trans (G.extMap_eq (p1aSphereStripSource n φ t)
      ⟨0,mem_closedBall_self zero_le_one⟩).symm
  have hBd : DifferentiableAt ℝ (chartAt Euc4 (B (φ p)) ∘ B) (φ p) :=
    (contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp (φ p)
          hB.contMDiffAt).differentiableAt (by simp)
  rw [p1a_transverseSign_congr_nhds orient hev EventuallyEq.rfl,
    manifoldTransverseSign4D_comp_diffeo_left orient hBd (hφ.differentiable (by simp) p)
      (det_ne_zero_of_bijective_euc2 (hφbij p)),hεφeq]
  have hhit : G.core (p1aSphereStripSource n φ p) = β q := (hEq p hp).symm.trans h
  rw [hεneq orient G β (φ p) q hhit, mul_assoc]
  rfl

end Signs

/-- Transport balanced signed finite sets along an injective chart
and one constant orientation factor. -/
theorem IsAlgebraicallyBalanced.image_constSign
    {X Y : Type*} {S : Set X} {s : X → ℤ} (h : IsAlgebraicallyBalanced S s)
    (f : X → Y) (hf : Set.InjOn f S)
    (t : Y → ℤ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (heq : ∀ x ∈ S, t (f x) = ε * s x) :
    IsAlgebraicallyBalanced (f '' S) t := by
  classical
  let e : S ≃ (f '' S) := Equiv.ofBijective
    (fun x => (⟨f x.1,⟨x.1,x.2,rfl⟩⟩ : f '' S))
    ⟨fun x y hxy => Subtype.ext (hf x.2 y.2 (congrArg Subtype.val hxy)),
      fun y => by obtain ⟨x,hx,hxy⟩ := y.2; exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩⟩
  rcases hε with rfl | rfl
  · exact h.of_equiv e (fun x => by change t (f x.1) = _; simpa using heq x.1 x.2)
  · exact h.neg.of_equiv e (fun x => by change t (f x.1) = _; simpa using heq x.1 x.2)

#print axioms Stage3MixedWhitneyArcs.currentSphereStrip_regular
#print axioms p1a_sphere_patch_constant_sign
#print axioms IsAlgebraicallyBalanced.image_constSign
end Poincare4DModern.Core
