import SBA5R4CaseCone
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff
namespace Poincare4D.SBA5.R4
open SmoothStageLead ThreeStageSmoothAtlas ParentCollarLead
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open InteriorHalfSpace (E4)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

def localParentCoordinates (P : ParentCollarR2 sign k N) (α β : ℝ) (q : Ambient) : E4 :=
  let c := collarCoordR (sign k) P.lam (toCollar q)
  !₂[c.1,c.2.1,c.2.2.1-α,c.2.2.2-β]

theorem local_parent_coordinates_smooth (P : ParentCollarR2 sign k N) (α β : ℝ) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) :
    ContDiffAt ℝ ∞ (localParentCoordinates P α β) q := by
  obtain ⟨Q,hQ⟩ := parent_local_model_inverse P
  have ht : ContDiff ℝ ∞ toCollar := by
    exact ((Complex.reCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd).prodMk
      (Complex.imCLM.contDiff.comp contDiff_fst).neg
  have hc := ((hQ q hq).1).comp q ht.contDiffAt
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · exact hc.fst
  · exact hc.snd.fst
  · exact hc.snd.snd.fst.sub contDiffAt_const
  · exact hc.snd.snd.snd.sub contDiffAt_const

theorem local_parent_inverse_data (P : ParentCollarR2 sign k N) (α β : ℝ) :
    ∃ Q : E4 → Ambient, ∀ q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε,
      ContDiffAt ℝ ∞ Q (localParentCoordinates P α β q) ∧
        Q (localParentCoordinates P α β q) = q := by
  obtain ⟨Q,hQ⟩ := parent_local_model_inverse P
  let M : E4 → ℝ × ℝ × ℝ × ℝ := fun y => (y 0,y 1,α+y 2,β+y 3)
  let undo : (ℝ × ℂ) × ℝ → Ambient := fun p =>
    (Complex.equivRealProdCLM.symm (p.1.1,-p.2),p.1.2)
  have hM : ContDiff ℝ ∞ M := by unfold M; fun_prop
  have hundo : ContDiff ℝ ∞ undo := by
    exact (Complex.equivRealProdCLM.symm.contDiff.comp
      (contDiff_fst.fst.prodMk contDiff_snd.neg)).prodMk contDiff_fst.snd
  refine ⟨fun y => undo (Q (M y)),?_⟩
  intro q hq
  have hMc : M (localParentCoordinates P α β q) = collarCoordR (sign k) P.lam (toCollar q) := by
    simp [M,localParentCoordinates]
  have hc := hQ q hq
  refine ⟨?_,?_⟩
  · have hd := hc.2.1
    rw [← hMc] at hd
    exact hundo.contDiffAt.comp _ (hd.comp _ hM.contDiffAt)
  · change undo (Q (M (localParentCoordinates P α β q))) = q
    rw [hMc,hc.2.2]
    apply Prod.ext
    · apply Complex.ext <;> simp [undo,toCollar]
    · rfl

theorem local_parent_plumbing_formula (P : ParentCollarR2 sign k N) (α β : ℝ)
    (q : Ambient) (u : H4) (hu : u.val = localParentCoordinates P α β q) :
    SBase.plumbingCoord α β u = collarRealR (sign k) P.lam (toCollar q) := by
  unfold SBase.plumbingCoord collarRealR
  rw [hu]
  simp [localParentCoordinates,SBase.cis,expI]

theorem local_parent_plumbing_identity (P : ParentCollarR2 sign k N) (σ η α β : ℝ)
    (hσ : |σ| < portRadius-normalRadius) (hp : 0 < η)
    (q : Ambient) (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε)
    (hl : P.η₀ ≤ q.1.re) (hr : q.1.re ≤ 1/2-P.η₀)
    (u : H4) (hu : u ∈ SBase.plumbingDomain σ η) (hval : u.val = localParentCoordinates P α β q) :
    P.G q ∈ (SBase.plumbingChart sign k σ η α β hσ hp).source ∧
      (SBase.plumbingChart sign k σ η α β hσ hp) (P.G q) = u := by
  let e := SBase.plumbingChart sign k σ η α β hσ hp
  obtain ⟨hreg,hg⟩ := P.local_formula q ⟨hq.1,RevPC.parentPiece_im hq⟩ (parent_regular P hq) hl hr
  have hrep : SBase.LocalRep sign k (collarRealR (sign k) P.lam (toCollar q)) (P.G q) := by
    refine ⟨(homeo sign k).symm ⟨_,hreg⟩,?_,hg⟩
    exact realization_symm sign k ⟨_,hreg⟩
  have htop := SBase.plumbingChart_topology sign k σ η α β hσ hp
  have hi := htop.2 u hu
  rw [local_parent_plumbing_formula P α β q u hval] at hi
  have he : e.symm u = P.G q := localRep_unique k hi hrep
  have hut : u ∈ e.target := htop.1 ▸ hu
  refine ⟨he ▸ e.map_target hut,?_⟩
  rw [← he]
  exact e.right_inv hut
end Poincare4D.SBA5.R4
