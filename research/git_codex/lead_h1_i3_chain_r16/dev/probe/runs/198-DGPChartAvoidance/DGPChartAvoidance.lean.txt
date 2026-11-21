import DGPBadParameters

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped ContDiff

namespace Poincare4D.H1.Handle.DGP
open I3C

private def xCoeff (b : ℂ → ℝ) (x : ℂ) : ℝ := b x * x.re
private def yCoeff (b : ℂ → ℝ) (x : ℂ) : ℝ := b x * x.im

private theorem xCoeff_smooth {b : ℂ → ℝ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (xCoeff b) := hb.mul Complex.reCLM.contDiff

private theorem yCoeff_smooth {b : ℂ → ℝ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (yCoeff b) := hb.mul Complex.imCLM.contDiff

private theorem xCoeff_deriv {b : ℂ → ℝ} (hb : ContDiff ℝ ∞ b) (x v : ℂ) :
    fderiv ℝ (xCoeff b) x v = b x * v.re + (fderiv ℝ b x v) * x.re := by
  have h := ((hb.differentiable (by simp) x).hasFDerivAt.mul
    (Complex.reCLM.hasFDerivAt (x := x))).fderiv
  change fderiv ℝ (b * ⇑Complex.reCLM) x v = _
  simpa [add_apply, smul_apply, smul_eq_mul, mul_comm] using (DFunLike.congr_fun h v)

private theorem yCoeff_deriv {b : ℂ → ℝ} (hb : ContDiff ℝ ∞ b) (x v : ℂ) :
    fderiv ℝ (yCoeff b) x v = b x * v.im + (fderiv ℝ b x v) * x.im := by
  have h := ((hb.differentiable (by simp) x).hasFDerivAt.mul
    (Complex.imCLM.hasFDerivAt (x := x))).fderiv
  change fderiv ℝ (b * ⇑Complex.imCLM) x v = _
  simpa [add_apply, smul_apply, smul_eq_mul, mul_comm] using (DFunLike.congr_fun h v)

private theorem pair_coeff_ne {b : ℂ → ℝ} {x y : ℂ} (hn : x ≠ y)
    (h : b x ≠ 0 ∨ b y ≠ 0) :
    b x - b y ≠ 0 ∨ xCoeff b x - xCoeff b y ≠ 0 ∨
      yCoeff b x - yCoeff b y ≠ 0 := by
  by_contra! hz
  obtain ⟨h₀,h₁,h₂⟩ := hz
  have he : b x = b y := sub_eq_zero.mp h₀
  have hbx : b x ≠ 0 := h.elim id (fun hy hx => hy (he.symm.trans hx))
  apply hn
  apply Complex.ext
  · have h' := sub_eq_zero.mp h₁
    unfold xCoeff at h'
    rw [← he] at h'
    exact mul_left_cancel₀ hbx h'
  · have h' := sub_eq_zero.mp h₂
    unfold yCoeff at h'
    rw [← he] at h'
    exact mul_left_cancel₀ hbx h'

private theorem jet_coeff_ne {b : ℂ → ℝ} (hb : ContDiff ℝ ∞ b) {x v : ℂ}
    (hx : b x ≠ 0) (hv : v ≠ 0) :
    fderiv ℝ b x v ≠ 0 ∨ fderiv ℝ (xCoeff b) x v ≠ 0 ∨
      fderiv ℝ (yCoeff b) x v ≠ 0 := by
  by_contra! h
  obtain ⟨h₀,h₁,h₂⟩ := h
  rw [xCoeff_deriv hb, h₀, zero_mul, add_zero] at h₁
  rw [yCoeff_deriv hb, h₀, zero_mul, add_zero] at h₂
  apply hv
  apply Complex.ext
  · simpa using (mul_eq_zero.mp h₁).resolve_left hx
  · simpa using (mul_eq_zero.mp h₂).resolve_left hx

private theorem chartPerturb_jet_local {f : ℂ → FiveSpace} {b : ℂ → ℝ} {x : ℂ}
    (hf : DifferentiableAt ℝ f x) (hb : ContDiff ℝ ∞ b) (p : TripleParameter) (v : ℂ) :
    fderiv ℝ (chartPerturb f b p) x v = fderiv ℝ f x v + (fderiv ℝ b x v) • p.1 +
      (fderiv ℝ (xCoeff b) x v) • p.2.1 + (fderiv ℝ (yCoeff b) x v) • p.2.2 := by
  have hd := (((hf.hasFDerivAt.add
    ((hb.differentiable (by simp) x).hasFDerivAt.smul_const p.1)).add
    (((xCoeff_smooth hb).differentiable (by simp) x).hasFDerivAt.smul_const p.2.1)).add
    (((yCoeff_smooth hb).differentiable (by simp) x).hasFDerivAt.smul_const p.2.2)).fderiv
  exact DFunLike.congr_fun hd v

theorem chartPerturb_derivative_at_zero_cutoff {f : ℂ → FiveSpace} {b : ℂ → ℝ} {x : ℂ}
    (hf : DifferentiableAt ℝ f x) (hb : ContDiff ℝ ∞ b) (hb₀ : ∀ z, 0 ≤ b z)
    (h : b x = 0) (p : TripleParameter) :
    fderiv ℝ (chartPerturb f b p) x = fderiv ℝ f x := by
  have hm : IsLocalMin b x := Filter.Eventually.of_forall fun z => h.symm ▸ hb₀ z
  apply ContinuousLinearMap.ext
  intro v
  have hd := chartPerturb_jet_local hf hb p v
  rw [hm.fderiv_eq_zero,xCoeff_deriv hb,yCoeff_deriv hb,h] at hd
  simpa [hm.fderiv_eq_zero] using hd

/-- A single small affine chart perturbation removes all collisions with an
active point, within its own sheet and against any finite family of other
sheets that is read in this chart. -/
theorem small_chart_perturbation_of_closed_reads
    {k : ℕ} {f : ℂ → FiveSpace} {O S : Set ℂ}
    (hO : IsOpen O) (hfO : ContDiffOn ℝ ∞ f O) (hf : DifferentiableOn ℝ f S)
    (g : Fin k → ℂ → FiveSpace) (R : Fin k → Set ℂ)
    (hg : ∀ i, DifferentiableOn ℝ (g i) (R i))
    {b : ℂ → ℝ} (hb : ContDiff ℝ ∞ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : TripleParameter, ‖p‖ < ε ∧
      (∀ x ∈ O, b x ≠ 0 → Injective (fderiv ℝ (chartPerturb f b p) x)) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → b x ≠ 0 ∨ b y ≠ 0 →
        chartPerturb f b p x ≠ chartPerturb f b p y) ∧
      (∀ i, ∀ x ∈ S, ∀ y ∈ R i, b x ≠ 0 → chartPerturb f b p x ≠ g i y) := by
  let J := Option (Option (Fin k))
  let T (i : J) : Set (ℂ × ℂ) := match i with
    | none => O ×ˢ univ
    | some none => S ×ˢ S
    | some (some i) => S ×ˢ R i
  let coeff (a : ℂ → ℝ) (i : J) (z : ℂ × ℂ) := match i with
    | none => fderiv ℝ a z.1 z.2
    | some none => a z.1 - a z.2
    | some (some _) => a z.1
  let rhs (i : J) (z : ℂ × ℂ) := match i with
    | none => -fderiv ℝ f z.1 z.2
    | some none => f z.2 - f z.1
    | some (some i) => g i z.2 - f z.1
  have hCoeff (a : ℂ → ℝ) (ha : ContDiff ℝ ∞ a) (i : J) :
      DifferentiableOn ℝ (coeff a i) (T i) := by
    cases i with
    | none =>
      have h : ContDiff ℝ 1 (fun z : ℂ × ℂ => fderiv ℝ a z.1 z.2) :=
        ((ha.fderiv_right (m := 1) (by simp)).comp contDiff_fst).clm_apply contDiff_snd
      exact (h.differentiable (by norm_num)).differentiableOn
    | some i =>
      cases i with
      | none =>
        have h : Differentiable ℝ (fun z : ℂ × ℂ => a z.1 - a z.2) :=
          ((ha.differentiable (by simp)).comp differentiable_fst).sub
            ((ha.differentiable (by simp)).comp differentiable_snd)
        exact h.differentiableOn
      | some _ =>
        exact ((ha.differentiable (by simp)).comp (differentiable_fst : Differentiable ℝ
          (Prod.fst : ℂ × ℂ → ℂ))).differentiableOn
  have hRhs (i : J) : DifferentiableOn ℝ (rhs i) (T i) := by
    cases i with
    | none =>
      have hDf : ContDiffOn ℝ 1 (fderiv ℝ f) O := hfO.fderiv_of_isOpen hO (by simp)
      have hC : ContDiffOn ℝ 1 (fun z : ℂ × ℂ => fderiv ℝ f z.1 z.2) (O ×ˢ univ) :=
        (hDf.comp contDiffOn_fst (fun _ hz => hz.1)).clm_apply contDiffOn_snd
      exact hC.neg.differentiableOn (by norm_num)
    | some i =>
      cases i with
      | none =>
        have ha : DifferentiableOn ℝ (fun z : ℂ × ℂ => f z.2) (S ×ˢ S) :=
          hf.comp differentiableOn_snd (fun _ h => h.2)
        have hb : DifferentiableOn ℝ (fun z : ℂ × ℂ => f z.1) (S ×ˢ S) :=
          hf.comp differentiableOn_fst (fun _ h => h.1)
        exact ha.sub hb
      | some i =>
        have ha : DifferentiableOn ℝ (fun z : ℂ × ℂ => g i z.2) (S ×ˢ R i) :=
          (hg i).comp differentiableOn_snd (fun _ h => h.2)
        have hb : DifferentiableOn ℝ (fun z : ℂ × ℂ => f z.1) (S ×ˢ R i) :=
          hf.comp differentiableOn_fst (fun _ h => h.1)
        exact ha.sub hb
  obtain ⟨p,hp,hgood⟩ := exists_small_good_triple_on T (coeff b) (coeff (xCoeff b)) (coeff (yCoeff b))
    rhs (hCoeff b hb) (hCoeff _ (xCoeff_smooth hb)) (hCoeff _ (yCoeff_smooth hb)) hRhs hε
  let G := chartPerturb f b p
  refine ⟨p,hp,?_,?_,?_⟩
  · intro x hx hxB
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hn
    apply hgood none (x,v) (show (x,v) ∈ T none from ⟨hx,mem_univ _⟩) (jet_coeff_ne hb hxB hn)
    have hfD := ((hfO x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    have h := chartPerturb_jet_local hfD hb p v
    change fderiv ℝ G x v = 0 at hv
    rw [hv] at h
    change (fderiv ℝ b x v) • p.1 + (fderiv ℝ (xCoeff b) x v) • p.2.1 +
      (fderiv ℝ (yCoeff b) x v) • p.2.2 = -fderiv ℝ f x v
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = fderiv ℝ f x v + (fderiv ℝ b x v) • p.1 + (fderiv ℝ (xCoeff b) x v) • p.2.1 +
        (fderiv ℝ (yCoeff b) x v) • p.2.2 := by abel
      _ = 0 := h.symm
  · intro x hx y hy hxy hbxy he
    apply hgood (some none) (x,y) (show (x,y) ∈ T (some none) from ⟨hx,hy⟩)
      (pair_coeff_ne hxy hbxy)
    change (b x-b y) • p.1 + (xCoeff b x-xCoeff b y) • p.2.1 +
      (yCoeff b x-yCoeff b y) • p.2.2 = f y-f x
    change G x = G y at he
    calc
      _ = G x-G y+(f y-f x) := by
        change _ = (f x+b x • p.1+xCoeff b x • p.2.1+yCoeff b x • p.2.2) -
          (f y+b y • p.1+xCoeff b y • p.2.1+yCoeff b y • p.2.2) + (f y-f x)
        simp only [sub_smul]
        abel
      _ = _ := by rw [he,sub_self,zero_add]
  · intro i x hx y hy hbX hEq
    apply hgood (some (some i)) (x,y) (show (x,y) ∈ T (some (some i)) from ⟨hx,hy⟩) (Or.inl hbX)
    change b x • p.1 + xCoeff b x • p.2.1 + yCoeff b x • p.2.2 = g i y-f x
    change G x = g i y at hEq
    rw [← hEq]
    dsimp [G,chartPerturb]
    abel

end Poincare4D.H1.Handle.DGP
