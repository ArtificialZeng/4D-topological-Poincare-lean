import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SphereExteriorSigns4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WhitneyMove4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact transport of the model two-scale move's balanced self and external
sets to the actual spherical source labels. This uses the smooth patch
formula, not merely a cardinality comparison of ambient intersections. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- Both moving coordinates carry the same orientation factor. It cancels
in the self-intersection sign, including the swapped ordering. -/
theorem p1a_gg_moving_both_of_model
    (G : GFamily (M := M) (K := K) (ι := ι)) (j₀ : ι)
    (n : SphereS2) (φ : Euc 2 → Euc 2) (hφinj : Function.Injective φ)
    (hφsm : ContDiff ℝ ∞ φ) (hφbij : ∀ p, Function.Bijective (fderiv ℝ φ p))
    (P_G : Set (Euc 2)) (f : Euc 2 → M)
    (hEq : ∀ p ∈ P_G, f p = (G j₀).core (p1aSphereStripSource n φ p))
    (hInt : ∀ p q, p ∈ P_G → q ∈ P_G → p ≠ q → f p = f q →
      p ∈ interior P_G ∧ q ∈ interior P_G)
    (hBal : IsAlgebraicallyBalanced
      {p : Euc 2 × Euc 2 | p.1 ∈ P_G ∧ p.2 ∈ P_G ∧ p.1 ≠ p.2 ∧ f p.1 = f p.2}
      (fun p => manifoldTransverseSign4D P.orient f f p.1 p.2)) :
    IsAlgebraicallyBalanced (p1aGGMovingBoth G j₀ (p1aSphereStripSource n φ '' P_G) j₀ j₀)
      (ggLocalSign (P := P) G j₀ j₀) := by
  let ψ := p1aSphereStripSource n φ
  have hψ := p1aSphereStripSource_injective n hφinj
  let R : Set (Euc 2 × Euc 2) := {p | p.1 ∈ P_G ∧ p.2 ∈ P_G ∧ p.1 ≠ p.2 ∧ f p.1 = f p.2}
  let g : Euc 2 × Euc 2 → SphereS2 × SphereS2 := fun p => (ψ p.1,ψ p.2)
  have hgi : Function.Injective g := fun a b h =>
    Prod.ext (hψ (congrArg Prod.fst h)) (hψ (congrArg Prod.snd h))
  have hImage : g '' R =
      p1aGGMovingBoth G j₀ (ψ '' P_G) j₀ j₀ := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨⟨?_,?_⟩,⟨rfl,x.1,hx.1,rfl⟩,⟨rfl,x.2,hx.2.1,rfl⟩⟩
      · intro he
        exact hx.2.2.1 (hψ (congrArg Prod.snd he))
      · exact (hEq _ hx.1).symm.trans (hx.2.2.2.trans (hEq _ hx.2.1))
    · rintro ⟨hp,⟨_,⟨x,hx,hxp⟩⟩,⟨_,⟨y,hy,hyp⟩⟩⟩
      refine ⟨(x,y),⟨hx,hy,?_,?_⟩,Prod.ext hxp hyp⟩
      · intro he
        exact hp.1 (Prod.ext rfl (hxp.symm.trans (congrArg ψ he |>.trans hyp)))
      · rw [hEq x hx,hEq y hy]
        change (G j₀).core (ψ x) = (G j₀).core (ψ y)
        rw [hxp,hyp]
        exact hp.2
  obtain ⟨ε,hε,hsign⟩ := p1a_sphere_patch_constant_sign P.orient
    (G j₀) n φ hφsm hφbij isOpen_interior f (fun p hp => hEq p (interior_subset hp))
  rw [← hImage]
  refine IsAlgebraicallyBalanced.image_constSign hBal g hgi.injOn
    (ggLocalSign (P := P) G j₀ j₀) 1 (Or.inl rfl) ?_
  intro p hp
  obtain ⟨hp1,hp2⟩ := hInt p.1 p.2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  let α := sphereLocalCoreMap4D (G j₀) (ψ p.1)
  let β := sphereLocalCoreMap4D (G j₀) (ψ p.2)
  let x := sphereLocalCoord4D (ψ p.1)
  let y := sphereLocalCoord4D (ψ p.2)
  have hα : α x = f p.1 := (p1a_sphere_local_core_at _ _).trans (hEq p.1 hp.1).symm
  have hβ : β y = f p.2 := (p1a_sphere_local_core_at _ _).trans (hEq p.2 hp.2.1).symm
  have h₁ := hsign p.1 hp1 f p.2 hp.2.2.2
  have h₂ := hsign p.2 hp2 α x (hp.2.2.2.symm.trans hα.symm)
  change manifoldTransverseSign4D P.orient f f p.1 p.2 =
    ε * manifoldTransverseSign4D P.orient α f x p.2 at h₁
  change manifoldTransverseSign4D P.orient f α p.2 x =
    ε * manifoldTransverseSign4D P.orient β α y x at h₂
  rw [← manifoldTransverseSign4D_swap P.orient (hα.trans hp.2.2.2),
    h₂,manifoldTransverseSign4D_swap P.orient (hα.trans (hp.2.2.2.trans hβ.symm))] at h₁
  change manifoldTransverseSign4D P.orient α β x y =
    1 * manifoldTransverseSign4D P.orient f f p.1 p.2
  rcases hε with rfl|rfl <;> simpa using h₁.symm

/-- One actual exterior chart, with its exterior sphere source map,
receives all its local signed pairs. The global sphere chart orientation
is identical to the external local chart; the moving chart contributes
just one constant factor, so the transported set remains balanced. -/
theorem p1a_gg_external_patch_balance
    (G : GFamily (M := M) (K := K) (ι := ι)) (j₀ j : ι)
    (n : SphereS2) (φ : Euc 2 → Euc 2) (hφinj : Function.Injective φ)
    (hφsm : ContDiff ℝ ∞ φ) (hφbij : ∀ p, Function.Bijective (fderiv ℝ φ p))
    (u₀ : SphereS2) (P_G V : Set (Euc 2)) (f ext : Euc 2 → M)
    (hEq : ∀ p ∈ P_G, f p = (G j₀).core (p1aSphereStripSource n φ p))
    (hExt : ∀ q ∈ V, ext q = sphereLocalCoreMap4D (G j) u₀ q)
    (hInt : ∀ p q, p ∈ P_G → q ∈ V → f p = ext q →
      p ∈ interior P_G ∧ q ∈ interior V)
    (hBal : IsAlgebraicallyBalanced
      {p : Euc 2 × Euc 2 | p.1 ∈ P_G ∧ p.2 ∈ V ∧ f p.1 = ext p.2}
      (fun p => manifoldTransverseSign4D P.orient f ext p.1 p.2)) :
    IsAlgebraicallyBalanced
      ((fun p : Euc 2 × Euc 2 => (p1aSphereStripSource n φ p.1,p1aSphereChartSource u₀ p.2)) ''
        {p : Euc 2 × Euc 2 | p.1 ∈ P_G ∧ p.2 ∈ V ∧ f p.1 = ext p.2})
      (ggLocalSign (P := P) G j₀ j) := by
  let ψ := p1aSphereStripSource n φ
  let ζ := p1aSphereChartSource u₀
  have hψ := p1aSphereStripSource_injective n hφinj
  have hζ := p1aSphereChartSource_injective u₀
  let g : Euc 2 × Euc 2 → SphereS2 × SphereS2 := fun p => (ψ p.1,ζ p.2)
  have hgi : Function.Injective g := fun a b h =>
    Prod.ext (hψ (congrArg Prod.fst h)) (hζ (congrArg Prod.snd h))
  obtain ⟨ε,hε,hsign⟩ := p1a_sphere_patch_constant_sign P.orient
    (G j₀) n φ hφsm hφbij isOpen_interior f (fun p hp => hEq p (interior_subset hp))
  refine IsAlgebraicallyBalanced.image_constSign hBal g hgi.injOn
    (ggLocalSign (P := P) G j₀ j) ε hε ?_
  intro p hp
  obtain ⟨hp1,hp2⟩ := hInt p.1 p.2 hp.1 hp.2.1 hp.2.2
  have hGerm : ext =ᶠ[𝓝 p.2] sphereLocalCoreMap4D (G j) u₀ := by
    filter_upwards [isOpen_interior.mem_nhds hp2] with q hq
    exact hExt q (interior_subset hq)
  have h₁ := hsign p.1 hp1 ext p.2 hp.2.2
  let α := sphereLocalCoreMap4D (G j₀) (ψ p.1)
  let x := sphereLocalCoord4D (ψ p.1)
  have hα : α x = f p.1 := (p1a_sphere_local_core_at _ _).trans (hEq p.1 hp.1).symm
  have hEqExt : α x = sphereLocalCoreMap4D (G j) u₀ p.2 :=
    hα.trans (hp.2.2.trans (hExt _ hp.2.1))
  have hsign₂ := p1a_sphere_exterior_chart_sign P.orient (G j) u₀ α x p.2 hEqExt
  change manifoldTransverseSign4D P.orient f ext p.1 p.2 =
    ε * manifoldTransverseSign4D P.orient α ext x p.2 at h₁
  have hR := p1a_transverseSign_congr_nhds P.orient
    (α := α) (x := x) EventuallyEq.rfl hGerm
  rw [hR,hsign₂] at h₁
  change manifoldTransverseSign4D P.orient α (sphereLocalCoreMap4D (G j) (ζ p.2)) x
      (sphereLocalCoord4D (ζ p.2)) =
    ε * manifoldTransverseSign4D P.orient f ext p.1 p.2
  change manifoldTransverseSign4D P.orient f ext p.1 p.2 =
    ε * manifoldTransverseSign4D P.orient α (sphereLocalCoreMap4D (G j) (ζ p.2)) x
      (sphereLocalCoord4D (ζ p.2)) at h₁
  rcases hε with rfl|rfl
  · simpa using h₁.symm
  · simp only [neg_mul, one_mul] at h₁ ⊢
    omega

/-- Finite disjoint external source patches can be grouped by the actual
sphere index. This is the signed sum used by the global GG edit. -/
theorem p1a_external_patch_union_balanced
    {n : ℕ} (G : GFamily (M := M) (K := K) (ι := ι)) (j₀ j : ι)
    (J : Finset (Fin n)) (B : Fin n → Set (SphereS2 × SphereS2))
    (hBal : ∀ l ∈ J, IsAlgebraicallyBalanced (B l) (ggLocalSign (P := P) G j₀ j))
    (hDisj : ∀ l ∈ J, ∀ l' ∈ J, l ≠ l' → Disjoint (B l) (B l'))
    (A : Set SphereS2)
    (hEq : p1aGGMovingLeft G j₀ A j₀ j = ⋃ l ∈ J, B l) :
    IsAlgebraicallyBalanced (p1aGGMovingLeft G j₀ A j₀ j) (ggLocalSign (P := P) G j₀ j) := by
  rw [hEq]
  exact IsAlgebraicallyBalanced.finset_biUnion hBal hDisj

end
#print axioms p1a_gg_moving_both_of_model
#print axioms p1a_gg_external_patch_balance
#print axioms p1a_external_patch_union_balanced
end Poincare4DModern.Core
