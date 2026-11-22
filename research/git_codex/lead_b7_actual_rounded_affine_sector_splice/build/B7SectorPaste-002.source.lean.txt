import B7SectorCollar

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped ContinuousMap
namespace Poincare4D.B7SectorSplice

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage physicalBoundary rootMark)
open GlobalSelfPlumbing (Ambient)
open SmoothStageLead SSRimCharts
open B7RimGerm (radialDepth rimPoint normalZeroSection)

variable {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
  {s' : SeamIndex S n} {s : SeamIndex Q m}
variable {P : Scale} {r η : ℝ}

theorem forwardNormal_continuous (δ : ℝ) : Continuous (forwardNormal δ) := by
  change Continuous (fun q : Ambient => -(((‖q.2‖ - δ : ℝ) : ℂ) +
    (q.1.im : ℂ) * Complex.I) * (Circle.exp (-(Real.pi/4)) : ℂ))
  fun_prop

theorem phaseWindow_open (τ : ℝ) : IsOpen (phaseWindow τ) :=
  isOpen_lt ((Complex.continuous_re.comp continuous_fst).sub continuous_const).abs continuous_const

theorem mem_own_phase (q : Ambient) : q ∈ phaseWindow q.1.re := by simp [phaseWindow]

theorem gamma_continuousOn (C : SeamCollar B s) : ContinuousOn C.Γ (seamModel s.delta C.ε) := by
  intro q hq
  let τ := q.1.re
  have hγ : ContinuousOn C.Γ (seamModel s.delta C.ε ∩ phaseWindow τ) :=
    continuousOn_iff_continuous_domRestrict.mpr (C.emb τ).continuous
  exact (hγ q ⟨hq,mem_own_phase q⟩).mono_of_mem_nhdsWithin
    (Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds ((phaseWindow_open τ).mem_nhds (mem_own_phase q))))

theorem lift_continuousOn (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) : ContinuousOn (lift P s'.delta r) (tube C' η) := by
  have hn : ContinuousOn (fun q => normal P (forwardNormal s'.delta q)) (tube C' η) :=
    (normal_continuousOn P).comp (forwardNormal_continuous _).continuousOn
      (fun _ hq => forwardNormal_mem_sector C' hq.1)
  have hi := Complex.continuous_im.comp_continuousOn hn
  have hr := Complex.continuous_re.comp_continuousOn hn
  have hdiv : ContinuousOn (fun q : Ambient => targetRadius P s'.delta r q / ‖q.2‖) (tube C' η) :=
    (continuousOn_const.add hr).div continuous_snd.norm.continuousOn
      (fun q hq => (tube_source_pos C' C F hq).ne')
  exact ((Complex.continuous_ofReal.comp (Complex.continuous_re.comp continuous_fst)).continuousOn.add
      ((Complex.continuous_ofReal.comp_continuousOn hi).mul continuousOn_const)).prodMk
    (hdiv.smul continuous_snd.continuousOn)

/-- Choice of a lift is immaterial by the actual collar overlap equation. -/
def formula (C' : SeamCollar B' s') (C : SeamCollar B s) (P : Scale) (r η : ℝ)
    (x : Stage S n) : Stage Q m := by
  classical
  exact if hx : x ∈ domain C' η then C.Γ (lift P s'.delta r hx.choose)
    else C.Γ (0,0)

theorem formula_rep (C' : SeamCollar B' s') (C : SeamCollar B s) (F : Fits P C' C r η)
    {q : Ambient} (hq : q ∈ tube C' η) :
    formula C' C P r η (C'.Γ q) = C.Γ (lift P s'.delta r q) := by
  have h : C'.Γ q ∈ domain C' η := ⟨q,hq,rfl⟩
  rw [formula, dite_eq_left h]
  exact overlap C' C F h.choose_spec.1 hq h.choose_spec.2

private def phasePatch (C' : SeamCollar B' s') (η τ : ℝ) :
    Set (seamModel s'.delta C'.ε ∩ phaseWindow τ : Set Ambient) :=
  {q | ‖forwardNormal s'.delta q.val‖ < η}

private theorem phasePatch_open (C' : SeamCollar B' s') (η τ : ℝ) :
    IsOpen (phasePatch C' η τ) :=
  isOpen_lt ((forwardNormal_continuous _).norm.comp continuous_subtype_val) continuous_const

private theorem domain_union (C' : SeamCollar B' s') (η : ℝ) :
    domain C' η = ⋃ τ, (fun q : (seamModel s'.delta C'.ε ∩ phaseWindow τ : Set Ambient) =>
      C'.Γ q.val) '' phasePatch C' η τ := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨q.1.re, ⟨q, hq.1, mem_own_phase q⟩, hq.2, rfl⟩
  · rintro ⟨τ,q,hq,rfl⟩
    exact ⟨q.val,⟨q.property.1,hq⟩,rfl⟩

theorem domain_open (C' : SeamCollar B' s') (η : ℝ) : IsOpen (domain C' η) := by
  rw [domain_union]
  exact isOpen_iUnion fun τ => (C'.emb τ).isOpenMap _ (phasePatch_open C' η τ)

theorem formula_continuousOn (C' : SeamCollar B' s') (C : SeamCollar B s) (F : Fits P C' C r η) :
    ContinuousOn (formula C' C P r η) (domain C' η) := by
  let f := formula C' C P r η
  have hg := (gamma_continuousOn C).comp (lift_continuousOn C' C F)
    (fun _ hq => lift_mem C' C F hq)
  rw [domain_union]
  apply ContinuousOn.iUnion_of_isOpen
  · intro τ x hx
    let e := fun q : (seamModel s'.delta C'.ε ∩ phaseWindow τ : Set Ambient) => C'.Γ q.val
    obtain ⟨q,hq,rfl⟩ := hx
    have hp : ContinuousOn (f ∘ e) (phasePatch C' η τ) :=
      (hg.comp continuous_subtype_val.continuousOn (fun y hy => ⟨y.property.1,hy⟩)).congr
        (fun y hy => formula_rep C' C F ⟨y.property.1,hy⟩)
    change Filter.map f (𝓝[e '' phasePatch C' η τ] e q) ≤ 𝓝 (f (e q))
    rw [← (C'.emb τ).isEmbedding.map_nhdsWithin_eq (phasePatch C' η τ) q, Filter.map_map]
    exact hp q hq
  · intro τ
    exact (C'.emb τ).isOpenMap _ (phasePatch_open C' η τ)

def spliceMap (C' : SeamCollar B' s') (C : SeamCollar B s) (F : Fits P C' C r η) :
    C(domain C' η, Stage Q m) :=
  ⟨fun x => formula C' C P r η x, continuousOn_iff_continuous_domRestrict.mp
    (formula_continuousOn C' C F)⟩

theorem spliceMap_injective (C' : SeamCollar B' s') (C : SeamCollar B s) (F : Fits P C' C r η) :
    Function.Injective (spliceMap C' C F) := by
  intro x y h
  obtain ⟨q,hq,hx⟩ := x.property
  obtain ⟨p,hp,hy⟩ := y.property
  change formula C' C P r η x.val = formula C' C P r η y.val at h
  rw [← hx, ← hy, formula_rep C' C F hq, formula_rep C' C F hp] at h
  apply Subtype.ext
  exact hx.symm.trans ((overlap_reverse C' C F hq hp h).trans hy)

theorem spliceMap_avoids_boundary (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) {q : Ambient} (hq : q ∈ tube C' η) :
    formula C' C P r η (C'.Γ q) ∉ physicalBoundary Q m := by
  rw [formula_rep C' C F hq, C.boundary _ (lift_mem C' C F hq)]
  intro hb
  have hρ := (fits_output C' C F hq).2.2
  rcases hb with h | h <;> linarith [h.2]

theorem rounded_agreement (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) {q : Ambient} (hq : q ∈ tube C' η)
    (ha : ‖forwardNormal s'.delta q‖ ≤ P.a) :
    ∃ (h : C'.Γ q ∈ B7FullRim.fullDomain C' C r P.c),
      formula C' C P r η (C'.Γ q) =
        B7FullRim.fullMap C' C r P.c P.c_pos.ne' ⟨C'.Γ q,h⟩ := by
  have hs : s'.delta - C'.ε < ‖q.2‖ := by
    have h := Complex.abs_re_le_norm (radialDepth s'.delta q)
    rw [rad_re, ← forwardNormal_norm] at h
    linarith [(abs_lt.mp (h.trans_lt hq.2)).1, F.source_lt]
  have he := lift_near (P := P) (r := r) C' hq.1 ha
  obtain ⟨h1,h2,h3⟩ := fits_output C' C F hq
  have hr : B7FullRim.radius s'.delta r P.c q = targetRadius P s'.delta r q := by
    unfold B7FullRim.radius B7FullRim.roundedNormal targetRadius
    rw [normal_near P (forwardNormal_mem_sector C' hq.1) ha]
  rw [he] at h2 h3
  have had : q ∈ B7FullRim.admissible C' C r P.c := ⟨hq.1,hs,hr ▸ h1,h2,h3⟩
  have hmem : C'.Γ q ∈ B7FullRim.fullDomain C' C r P.c := by
    rw [B7FullRim.fullDomain_eq_image]
    exact ⟨q,had,rfl⟩
  refine ⟨hmem,?_⟩
  rw [B7FullRim.fullMap_rep C' C r P.c P.c_pos.ne' ⟨C'.Γ q,hmem⟩ had rfl, formula_rep C' C F hq, he]

end Poincare4D.B7SectorSplice
