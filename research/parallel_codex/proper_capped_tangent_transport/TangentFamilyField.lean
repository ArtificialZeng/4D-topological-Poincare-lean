import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.BigOperators.Pi

/-! A genuine compactly supported tangential correction for a smooth family
on the five-dimensional halfspace. The field is produced from regularity
of the original spatial differential and of its boundary restriction. -/
noncomputable section
set_option autoImplicit false
open Set Filter Function Topology
open scoped ContDiff Manifold BigOperators
namespace Poincare4D.ProperCappedTangentTransport

abbrev Horizontal := Fin 4 → ℝ
abbrev Space := ℝ × Horizontal
/-- Normal coordinate first, family parameter last. -/
abbrev State := ℝ × (Horizontal × ℝ)

def spaceIncl : Space →L[ℝ] State :=
  (ContinuousLinearMap.fst ℝ ℝ Horizontal).prod
    ((ContinuousLinearMap.snd ℝ ℝ Horizontal).prod (0 : Space →L[ℝ] ℝ))
def spaceD (F : State → ℝ) (p : State) : Space →L[ℝ] ℝ :=
  (fderiv ℝ F p).comp spaceIncl
def boundaryD (F : State → ℝ) (p : State) : Horizontal →L[ℝ] ℝ :=
  (spaceD F p).comp (ContinuousLinearMap.inr ℝ ℝ Horizontal)
def normalCoefficient (F : State → ℝ) (p : State) : ℝ :=
  fderiv ℝ F p (1,(0,0))
def horizontalCoefficient (F : State → ℝ) (p : State) (i : Fin 4) : ℝ :=
  fderiv ℝ F p (0,(Pi.single i 1,0))
def timeCoefficient (F : State → ℝ) (p : State) : ℝ :=
  fderiv ℝ F p (0,(0,1))
def weightedGradient (F : State → ℝ) (p : State) : Space :=
  (p.1^2 * normalCoefficient F p, horizontalCoefficient F p)
def denominator (F : State → ℝ) (p : State) : ℝ :=
  (p.1 * normalCoefficient F p)^2 + ∑ i, (horizontalCoefficient F p i)^2

private theorem horizontal_decomposition (L : Horizontal →L[ℝ] ℝ) (v : Horizontal) :
    L v = ∑ i, v i * L (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum,map_smul,smul_eq_mul]

private theorem boundaryD_zero {F : State → ℝ} {p : State}
    (h : ∀ i, horizontalCoefficient F p i=0) : boundaryD F p=0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [horizontal_decomposition]
  simp only [boundaryD,spaceD,ContinuousLinearMap.comp_apply]
  change (∑ i, v i * horizontalCoefficient F p i)=0
  simp [h]

private theorem spaceD_zero {F : State → ℝ} {p : State}
    (hn : normalCoefficient F p=0) (hh : ∀ i,horizontalCoefficient F p i=0) : spaceD F p=0 := by
  apply ContinuousLinearMap.ext
  rintro ⟨a,v⟩
  have he : (a,v) = a • (1,(0:Horizontal))+(0,v) := by ext <;> simp
  rw [he,map_add,map_smul]
  have h1 : spaceD F p (1,(0:Horizontal))=normalCoefficient F p := rfl
  have h2 : spaceD F p (0,v)=boundaryD F p v := rfl
  rw [h1,h2,boundaryD_zero hh,hn]
  simp

/-- The weighted normal-square denominator is strictly positive from the
actual regular differential, including at every boundary point. -/
theorem denominator_pos {F : State → ℝ} {p : State} (hp : 0≤p.1)
    (hinterior : 0<p.1 → spaceD F p≠0)
    (hboundary : p.1=0 → boundaryD F p≠0) : 0<denominator F p := by
  have hs : 0≤∑ i, (horizontalCoefficient F p i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_contra hnot
  have hz : denominator F p=0 := le_antisymm (not_lt.mp hnot) (add_nonneg (sq_nonneg _) hs)
  have hall : ∀i,horizontalCoefficient F p i=0 := by
    intro i
    have hi : (horizontalCoefficient F p i)^2 ≤ ∑ j, (horizontalCoefficient F p j)^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hsq : (horizontalCoefficient F p i)^2=0 := by dsimp [denominator] at hz; nlinarith [sq_nonneg (p.1*normalCoefficient F p)]
    exact (sq_eq_zero_iff).mp hsq
  by_cases hn : p.1=0
  · exact hboundary hn (boundaryD_zero hall)
  · have hp' : 0<p.1 := lt_of_le_of_ne hp (Ne.symm hn)
    have ha : normalCoefficient F p=0 := by
      have hmul : p.1*normalCoefficient F p=0 := by dsimp [denominator] at hz; nlinarith [sq_nonneg (p.1*normalCoefficient F p)]
      exact (mul_eq_zero.mp hmul).resolve_left hn
    exact hinterior hp' (spaceD_zero ha hall)

/-- The actual spatial derivative of the weighted gradient is its positive
normal-square denominator. -/
theorem spaceD_weightedGradient (F : State → ℝ) (p : State) :
    spaceD F p (weightedGradient F p)=denominator F p := by
  have he : weightedGradient F p=
      (p.1^2*normalCoefficient F p) • (1,(0:Horizontal)) +
        (0,horizontalCoefficient F p) := by ext <;> simp [weightedGradient]
  rw [he,map_add,map_smul]
  have hn : spaceD F p (1,(0:Horizontal))=normalCoefficient F p := rfl
  have hh : spaceD F p (0,horizontalCoefficient F p)=boundaryD F p (horizontalCoefficient F p) := rfl
  rw [hn,hh,horizontal_decomposition]
  change (p.1^2*normalCoefficient F p)*normalCoefficient F p +
    ∑ i,horizontalCoefficient F p i * horizontalCoefficient F p i=denominator F p
  simp only [denominator,pow_two]
  ring

private theorem smooth_coefficients {F : State → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (normalCoefficient F) ∧
    (∀i,ContDiff ℝ ∞ (fun p=>horizontalCoefficient F p i)) ∧
    ContDiff ℝ ∞ (timeCoefficient F) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ F) := (contDiff_infty_iff_fderiv.mp hF).2
  exact ⟨hD.clm_apply contDiff_const,fun _=>hD.clm_apply contDiff_const,hD.clm_apply contDiff_const⟩

private theorem smooth_gradient_denominator {F : State → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (weightedGradient F) ∧ ContDiff ℝ ∞ (denominator F) := by
  obtain ⟨hn,hh,_⟩ := smooth_coefficients hF
  have hv : ContDiff ℝ ∞ (horizontalCoefficient F) := contDiff_pi.mpr hh
  refine ⟨((contDiff_fst.pow 2).mul hn).prodMk hv,?_⟩
  exact ((contDiff_fst.mul hn).pow 2).add (ContDiff.sum fun i _=>(hh i).pow 2)

private theorem smooth_cutoff_mul {β : State → ℝ} {v : State → Space} {O : Set State}
    (hβ : ContDiff ℝ ∞ β) (hO : IsOpen O) (hv : ContDiffOn ℝ ∞ v O)
    (hs : tsupport β⊆O) : ContDiff ℝ ∞ (fun p=>β p • v p) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p∈tsupport β
  · exact hβ.contDiffAt.smul (hv.contDiffAt (hO.mem_nhds (hs hp)))
  · apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds hp] with q hq
    rw [image_eq_zero_of_notMem_tsupport hq,zero_smul]

/-- From raw regularity of a family, produce a smooth compactly supported
field tangent to the ENTIRE boundary hyperplane and cancelling its parameter
velocity on K. The prescribed open support region is genuinely attained. -/
theorem exists_compact_tangent_correction (F : State → ℝ) (hF : ContDiff ℝ ∞ F)
    (K O : Set State) (hK : IsCompact K) (hO : IsOpen O) (hKO : K⊆O)
    (hhalf : ∀p∈K,0≤p.1)
    (hinterior : ∀p∈K,0<p.1 → spaceD F p≠0)
    (hboundary : ∀p∈K,p.1=0 → boundaryD F p≠0) :
    ∃V : State → Space, ContDiff ℝ ∞ V ∧ IsCompact (tsupport V) ∧
      tsupport V⊆O ∧ (∀s x,(V (0,(x,s))).1=0) ∧
      (∀p,timeCoefficient F p=0→V p=0) ∧
      (∀p∈K,spaceD F p (V p)+timeCoefficient F p=0) ∧
      ∃N : Set State,IsOpen N ∧ K⊆N ∧
        ∀p∈N,spaceD F p (V p)+timeCoefficient F p=0 := by
  have hd := (smooth_gradient_denominator hF).2
  let A : Set State := O ∩ {p|0<denominator F p}
  have hA : IsOpen A := hO.inter (isOpen_lt continuous_const hd.continuous)
  have hKA : K⊆A := fun p hp=>⟨hKO hp,denominator_pos (hhalf p hp) (hinterior p hp) (hboundary p hp)⟩
  obtain ⟨B,hB,hKB,hBA,hBc⟩ := exists_open_between_and_isCompact_closure hK hA hKA
  obtain ⟨β,hβ1,hβ0,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I:=𝓘(ℝ,State)) (n:=⊤) hK.isClosed (hKB.trans (hB.subset_interior_closure))
  have hβ : ContDiff ℝ ∞ (β : State→ℝ) := β.contMDiff.contDiff
  have hsupport : tsupport (β : State→ℝ)⊆closure B := by
    apply closure_minimal
    · intro p hp
      by_contra hn
      exact hp (hβ0 p hn)
    · exact isClosed_closure
  let v : State→Space := fun p=> (-(timeCoefficient F p)/(denominator F p)) • weightedGradient F p
  have hv : ContDiffOn ℝ ∞ v A := by
    intro p hp
    exact (((smooth_coefficients hF).2.2.contDiffAt.neg.mul (hd.contDiffAt.inv (ne_of_gt hp.2))).smul
      (smooth_gradient_denominator hF).1.contDiffAt).contDiffWithinAt
  let V : State→Space := fun p=>β p • v p
  have hsV : tsupport V⊆tsupport (β : State→ℝ) := tsupport_smul_subset_left _ _
  refine ⟨V,smooth_cutoff_mul hβ hA hv (hsupport.trans hBA),
    hBc.of_isClosed_subset (isClosed_tsupport V) (hsV.trans hsupport),
    hsV.trans (hsupport.trans (hBA.trans inter_subset_left)),?_,?_,?_⟩
  · intro s x
    simp [V,v,weightedGradient]
  · intro p hp
    simp [V,v,hp]
  · have hcancel (p : State) (hp : p∈A) (hb : β p=1) :
        spaceD F p (V p)+timeCoefficient F p=0 := by
      have hden : denominator F p≠0 := ne_of_gt hp.2
      simp only [V,hb,one_smul,v,map_smul,smul_eq_mul,spaceD_weightedGradient]
      field_simp
      ring
    refine ⟨fun p hp=>hcancel p (hKA hp) (hβ1.self_of_nhdsSet p hp),
      A ∩ interior {p | β p=1},hA.inter isOpen_interior,?_,?_⟩
    · intro p hp
      exact ⟨hKA hp,mem_interior_iff_mem_nhds.mpr (hβ1.filter_mono (nhds_le_nhdsSet hp))⟩
    · intro p hp
      exact hcancel p hp.1 (interior_subset (s := {p | β p = 1}) hp.2)
