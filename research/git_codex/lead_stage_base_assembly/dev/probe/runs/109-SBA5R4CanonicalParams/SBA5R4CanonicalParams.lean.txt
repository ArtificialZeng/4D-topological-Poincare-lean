import SBA5R4CompatOnBridge
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace Poincare4D.SBA5.R4
open ParentCollarLead
open SmoothStageLead
open GlobalSelfPlumbing (Ambient)
open InteriorHalfSpace (E4 modelChart)
open GlobalPlumbingInteriorAtlas (ambientEquiv)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

def parentCoords (q : Ambient) : E4 := !₂[-q.1.im,q.1.re,q.2.re,q.2.im]
def parentParamsE (y : E4) : Ambient := (⟨y 1,-y 0⟩,⟨y 2,y 3⟩)

@[simp] theorem parentParamsE_coords (q : Ambient) : parentParamsE (parentCoords q) = q := by
  apply Prod.ext <;> apply Complex.ext <;> simp [parentCoords,parentParamsE]

theorem contDiff_parentCoords : ContDiff ℝ ∞ parentCoords := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun q : Ambient => -q.1.im)
    exact (Complex.imCLM.contDiff.comp contDiff_fst).neg
  · change ContDiff ℝ ∞ (fun q : Ambient => q.1.re)
    exact Complex.reCLM.contDiff.comp contDiff_fst
  · change ContDiff ℝ ∞ (fun q : Ambient => q.2.re)
    exact Complex.reCLM.contDiff.comp contDiff_snd
  · change ContDiff ℝ ∞ (fun q : Ambient => q.2.im)
    exact Complex.imCLM.contDiff.comp contDiff_snd

theorem contDiff_parentParamsE : ContDiff ℝ ∞ parentParamsE := by
  have h1 : ContDiff ℝ ∞ (fun y : E4 => (y 1,-y 0)) := by fun_prop
  have h2 : ContDiff ℝ ∞ (fun y : E4 => (y 2,y 3)) := by fun_prop
  exact (Complex.equivRealProdCLM.symm.contDiff.comp h1).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp h2)

theorem raw_parent_canonical_overlap (P : ParentCollarR2 sign k N) (τ : ℝ)
    (b : Option (FiniteKinkPorts.Label n)) (x : SBase.Block sign)
    (hx : x ∈ (rawParentChart P τ).source) (hb : x ∈ (SBase.blockPatch sign b).half.source) :
    ∃ q : negWindow (ExplicitFiniteGeneratorTubes.radius sign k) P.ε τ,
    ∃ r : ThreeStageSmoothAtlas.blockSrc b,
      P.G q = x ∧ (SBase.blockPatch sign b).map r = x ∧
      ((rawParentChart P τ) x).val = parentCoords q ∧
      (SBase.blockPatch sign b).half x = modelChart (ambientEquiv r.val) := by
  rw [rawParentChart_source] at hx
  obtain ⟨q,hq,hqx⟩ := hx
  rw [AmbientPatch.half_source] at hb
  obtain ⟨r,hr⟩ := hb
  have hn : x ∉ FiniteKinkBoundary.boundarySet sign := by
    rw [← hr]
    exact (ThreeStageSmoothAtlas.blockMap sign b r).property
  have hi : q.1.im < 0 := by
    have hle := RevPC.parentPiece_im hq.1
    have hne : q.1.im ≠ 0 := by
      intro he
      apply hn
      rw [← hqx]
      exact (P.boundary q ⟨hq.1.1,hle⟩).mpr he
    exact lt_of_le_of_ne hle hne
  let p : negWindow (ExplicitFiniteGeneratorTubes.radius sign k) P.ε τ :=
    ⟨q,⟨⟨⟨hq.1.1,hi.le⟩,hq.2⟩,hi⟩⟩
  refine ⟨p,r,hqx,hr,?_,?_⟩
  · rw [← hqx,rawParentChart_apply P τ q hq]
    rfl
  · rw [← hr,AmbientPatch.half_apply]
end Poincare4D.SBA5.R4
