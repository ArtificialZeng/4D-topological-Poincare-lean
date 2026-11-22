import H2KMarkPlanar

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped ContDiff

namespace Poincare4D.H2K
open H2F H2L

abbrev MarkPlane := ℝ × ℝ

def markSigned (s : Bool) : MarkPlane ≃L[ℝ] MarkPlane :=
  (if s then ContinuousLinearEquiv.refl ℝ ℝ else ContinuousLinearEquiv.neg ℝ).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)

theorem markSigned_apply (s : Bool) (p : MarkPlane) :
    markSigned s p = (markCutInward s p,p.2) := by
  cases s <;> rfl

theorem mark_rank_on_line {F : MarkPlane → ℝ} {p v : MarkPlane}
    (hF : DifferentiableAt ℝ F p)
    (hline : ∀ t : ℝ, F (p+t • v) = F p + t) :
    Surjective (fderiv ℝ F p) := by
  have hc : HasDerivAt (fun t : ℝ => p+t • v) v 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have h₁ := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp)
  have h₂ : HasDerivAt (fun t : ℝ => F (p+t • v)) 1 0 := by
    rw [show (fun t : ℝ => F (p+t • v)) = (fun t : ℝ => F p + id t) from funext hline]
    exact (hasDerivAt_id (0:ℝ)).const_add (F p)
  have hv : fderiv ℝ F p v = 1 := h₁.unique h₂
  intro y
  exact ⟨y • v,by rw [map_smul,hv,smul_eq_mul,mul_one]⟩

/-- The planar single-face chart consumes one regular defining function. -/
structure MarkPlanarFace (S : Set MarkPlane) (p : MarkPlane) where
  depth : MarkPlane → ℝ
  smooth : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ depth q
  rank : Surjective (fderiv ℝ depth p)
  read : ∀ᶠ q in 𝓝 p, q ∈ S ↔ 0 ≤ depth q

/-- At least one of the three bevel inequalities is strict. The remaining
pair is a local affine coordinate system even at either bevel vertex. -/
structure MarkPlanarPair (S : Set MarkPlane) (p : MarkPlane) where
  depth : MarkPlane → MarkPlane
  smooth : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ depth q
  rank : Surjective (fderiv ℝ depth p)
  read : ∀ᶠ q in 𝓝 p, q ∈ S ↔ 0 ≤ (depth q).1 ∧ 0 ≤ (depth q).2

def markChamfer_regular {r : ℝ} (hr : 0 < r) (s : Bool) (p : MarkPlane) :
    MarkPlanarFace (markChamfer r s) p where
  depth := chamfer r ∘ markSigned s
  smooth := Filter.Eventually.of_forall (fun _ =>
    ((chamfer_smooth hr).comp (markSigned s).contDiff).contDiffAt)
  rank := by
    have h := (chamfer_smooth hr).differentiable (by simp) (markSigned s p)
    rw [fderiv_comp p h (markSigned s).differentiableAt]
    have he : fderiv ℝ (markSigned s : MarkPlane → MarkPlane) p = (markSigned s).toContinuousLinearMap :=
      (markSigned s).toContinuousLinearMap.hasFDerivAt.fderiv
    rw [he]
    apply Surjective.comp _ (markSigned s).surjective
    intro t
    refine ⟨t • (1,1),?_⟩
    change fderiv ℝ (chamfer r) (markSigned s p) (t • (1,1)) = t
    rw [map_smul,chamfer_inward_derivative hr,smul_eq_mul,mul_one]
  read := Filter.Eventually.of_forall (fun q => by rw [comp_apply,markSigned_apply]; rfl)

private theorem markBevel_affine (r : ℝ) (L : MarkPlane ≃L[ℝ] MarkPlane) (p : MarkPlane)
    (offset : MarkPlane)
    (hr : ∀ᶠ q in 𝓝 p, q ∈ markBevel r true ↔
      0 ≤ (L q + offset).1 ∧ 0 ≤ (L q + offset).2) :
    Nonempty (MarkPlanarPair (markBevel r true) p) := by
  refine ⟨⟨fun q => L q + offset,Filter.Eventually.of_forall fun _ =>
    (L.contDiff.add contDiff_const).contDiffAt,?_,hr⟩⟩
  have hd : HasFDerivAt (fun q : MarkPlane => L q+offset) L.toContinuousLinearMap p :=
    L.toContinuousLinearMap.hasFDerivAt.add_const offset
  rw [hd.fderiv]
  exact L.surjective

theorem markBevel_pos_regular {r : ℝ} (hr : 0 < r) {p : MarkPlane}
    (hp : p ∈ markBevel r true) : Nonempty (MarkPlanarPair (markBevel r true) p) := by
  let L : MarkPlane ≃L[ℝ] MarkPlane :=
    { toFun := fun q => (q.2,q.1+q.2)
      invFun := fun q => (q.2-q.1,q.1)
      left_inv := by intro x; ext <;> simp
      right_inv := by intro x; ext <;> simp
      map_add' := by intro x y; ext <;> simp <;> ring
      map_smul' := by intro m x; ext <;> simp [mul_add]
      continuous_toFun := continuous_snd.prodMk (continuous_fst.add continuous_snd)
      continuous_invFun := (continuous_snd.sub continuous_fst).prodMk continuous_fst }
  by_cases h : 0 < p.1
  · apply markBevel_affine r L p (0,-r)
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h] with q hq
    change (0 ≤ q.2 ∧ 0 ≤ q.1 ∧ r ≤ q.2+q.1) ↔
      (0 ≤ q.2+0 ∧ 0 ≤ q.1+q.2 + -r)
    constructor
    · rintro ⟨hg,_,hfg⟩
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨hg,hfg⟩
      exact ⟨by linarith,le_of_lt hq,by linarith⟩
  · have h' : 0 < p.2 := by
      change 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ r ≤ p.2+p.1 at hp
      linarith [hp.2.2]
    apply markBevel_affine r ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans L) p (0,-r)
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h'] with q hq
    change (0 ≤ q.2 ∧ 0 ≤ q.1 ∧ r ≤ q.2+q.1) ↔
      (0 ≤ q.1+0 ∧ 0 ≤ q.2+q.1 + -r)
    constructor
    · rintro ⟨_,hf,hfg⟩
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨hf,hfg⟩
      exact ⟨le_of_lt hq,by linarith,by linarith⟩

theorem markBevel_regular {r : ℝ} (hr : 0 < r) (s : Bool) {p : MarkPlane}
    (hp : p ∈ markBevel r s) : Nonempty (MarkPlanarPair (markBevel r s) p) := by
  let L := markSigned s
  have hh (q : MarkPlane) : L q ∈ markBevel r true ↔ q ∈ markBevel r s := by
    change markSigned s q ∈ _ ↔ _
    rw [markSigned_apply]
    rfl
  obtain ⟨D⟩ := markBevel_pos_regular hr ((hh p).2 hp)
  have he := ((L.continuous.continuousAt : ContinuousAt L p).eventually D.smooth)
  have hD := he.self_of_nhds
  refine ⟨⟨D.depth ∘ L,he.mono (fun q h => h.comp q (L.contDiff.contDiffAt)),?_,?_⟩⟩
  · have hL : fderiv ℝ (L : MarkPlane → MarkPlane) p = L.toContinuousLinearMap :=
      L.toContinuousLinearMap.hasFDerivAt.fderiv
    rw [fderiv_comp p (hD.differentiableAt (by simp)) L.differentiableAt,hL]
    exact D.rank.comp L.surjective
  · exact (L.continuous.continuousAt.eventually D.read).mono (fun q h => (hh q).symm.trans h)

end Poincare4D.H2K
