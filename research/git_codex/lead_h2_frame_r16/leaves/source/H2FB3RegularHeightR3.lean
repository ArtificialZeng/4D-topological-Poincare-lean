import H2FB3ExpHeightR3

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F

open DifferentialGeometry.Topology
open CompactTriadInterface (Corner5 triadModel)
open TriadContractR3 (Faces Filtration)
open TriadContractR5 (BoundaryFour LevelCollar Regular Sides Horizontal)

variable {X : Type} [TopologicalSpace X] [ChartedSpace Corner5 X]

def rescaledHeightR3 (f : C(X,ℝ)) : C(X,ℝ) :=
  ⟨fun x => expHeightMapR3 (f x), expHeightMapR3_smooth.continuous.comp f.continuous⟩

private def expProduct (B : BoundaryFour) : OpenPartialHomeomorph (B.carrier × ℝ) (B.carrier × ℝ) :=
  (OpenPartialHomeomorph.refl _).prod expHeightMapR3

private theorem expProduct_source (B : BoundaryFour) : (expProduct B).source = univ := by
  change (univ : Set B.carrier) ×ˢ (univ : Set ℝ) = univ
  exact univ_prod_univ

private theorem expProduct_forward_smooth (B : BoundaryFour) :
    ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) ∞ (expProduct B) :=
  contMDiff_fst.prodMk (expHeightMapR3_smooth.comp contMDiff_snd)

private theorem expProduct_inverse_smooth (B : BoundaryFour) :
    ContMDiffOn ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) ∞
      (expProduct B).symm (expProduct B).target :=
  contMDiff_fst.contMDiffOn.prodMk
    (expHeightMapR3_inv_smooth.comp contMDiff_snd.contMDiffOn (fun _ hx => hx.2))

/-- The regular chart keeps its base and reparameterizes only the real
height coordinate. -/
def rescaledLevelCollarR3 {f : C(X,ℝ)} {c : ℝ} (E : LevelCollar f c) :
    LevelCollar (rescaledHeightR3 f) (expHeightMapR3 c) := by
  let T := expProduct E.base
  have hSource : (E.collar.trans T).source = E.collar.source := by
    rw [OpenPartialHomeomorph.trans_source,expProduct_source]
    simp
  refine { base := E.base
           collar := E.collar.trans T
           level_source := ?_
           level_target := ?_
           height_eq := ?_
           forward_smooth := ?_
           inverse_smooth := ?_ }
  · intro x hx
    rw [hSource]
    exact E.level_source x (expHeightMapR3_strict.injective hx)
  · intro b
    rw [OpenPartialHomeomorph.trans_target]
    have hc : c ∈ expHeightMapR3.source := mem_univ _
    have hh := expHeightMapR3.map_source hc
    have hEq := expHeightMapR3.left_inv hc
    exact ⟨⟨mem_univ _,hh⟩,by
      change (b,expHeightMapR3.symm (expHeightMapR3 c)) ∈ E.collar.target
      rw [hEq]
      exact E.level_target b⟩
  · intro x hx
    change expHeightMapR3 (E.collar x).2 = expHeightMapR3 (f x)
    exact congrArg expHeightMapR3 (E.height_eq x (hSource ▸ hx))
  · rw [hSource]
    exact (expProduct_forward_smooth E.base).comp_contMDiffOn E.forward_smooth
  · rw [OpenPartialHomeomorph.trans_target]
    exact E.inverse_smooth.comp
      ((expProduct_inverse_smooth E.base).mono inter_subset_left) inter_subset_right

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
  {FX : Faces X} {D : Filtration (A := A) (B := B) FX}

private theorem sublevel_eq (f : C(X,ℝ)) (c : ℝ) :
    {x | f x ≤ c} = {x | rescaledHeightR3 f x ≤ expHeightMapR3 c} := by
  ext x
  exact expHeightMapR3_strict.le_iff_le.symm

def rescaledRegularR3 (R : Regular D) : Regular D where
  height := rescaledHeightR3 R.height
  smooth := expHeightMapR3_smooth.comp R.smooth
  lower := fun x hx => by
    change expHeightMapR3 (R.height x) = 0
    rw [R.lower x hx,expHeightMapR3_zero]
  upper := fun x hx => by
    change expHeightMapR3 (R.height x) = 1
    rw [R.upper x hx,expHeightMapR3_one]
  cuts := fun i => expHeightMapR3 (R.cuts i)
  cut_order := ⟨expHeightMapR3_zero ▸ expHeightMapR3_strict R.cut_order.1,
    expHeightMapR3_strict R.cut_order.2.1,
    expHeightMapR3_one ▸ expHeightMapR3_strict R.cut_order.2.2⟩
  regular := by
    intro i x hx
    have he : R.height x = R.cuts i := expHeightMapR3_strict.injective hx
    change Surjective (mfderiv triadModel 𝓘(ℝ,ℝ) (expHeightMapR3 ∘ R.height) x)
    rw [mfderiv_comp x (expHeightMapR3_smooth.mdifferentiableAt (by simp))
      (R.smooth.mdifferentiableAt (by simp))]
    exact (expHeightMapR3_deriv_surj (R.height x)).comp (R.regular i x he)
  collars := fun i => rescaledLevelCollarR3 (R.collars i)
  initial := R.initial.trans (Homeomorph.setCongr (sublevel_eq R.height (R.cuts 0)))
  middle := R.middle.trans (Homeomorph.setCongr (sublevel_eq R.height (R.cuts 1)))
  initial_upper := fun x => (R.initial_upper x).trans expHeightMapR3_strict.injective.eq_iff.symm
  middle_upper := fun x => (R.middle_upper x).trans expHeightMapR3_strict.injective.eq_iff.symm
  initial_transport := R.initial_transport
  middle_transport := R.middle_transport
  initial_start := R.initial_start
  initial_end := R.initial_end
  middle_start := R.middle_start
  middle_end := R.middle_end
  initial_fixed := R.initial_fixed
  middle_fixed := R.middle_fixed

def rescaledHorizontalR3 {S : Sides D} {R : Regular D} (h : Horizontal S R) :
    Horizontal S (rescaledRegularR3 R) where
  initial_side := h.initial_side
  middle_side := h.middle_side
  initial_horizontal := h.initial_horizontal
  middle_horizontal := h.middle_horizontal
  initial_transport_side := h.initial_transport_side
  middle_transport_side := h.middle_transport_side
  initial_transport_horizontal := h.initial_transport_horizontal
  middle_transport_horizontal := h.middle_transport_horizontal

end Poincare4D.H2F
