import ARCLevelProduct
import ARCEndParam
import HTP2RadialSection
noncomputable section
open Set Function Metric Filter Topology
open scoped ContDiff
namespace ARC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Use endpoint straightening to make the supplied axis affine before
normalizing the last coordinate to the given height. -/
theorem level_product_chart_via_straightening (n : ℕ) (hn : Module.finrank ℝ E = n + 1)
    {g : E → ℝ} {S : Set E} (hS : IsOpen S) (hg : ContDiffOn ℝ ∞ g S)
    {a : ℝ → E} {J : Set ℝ} (hJ : IsOpen J) (h0J : (0:ℝ) ∈ J)
    (ha : ContDiffOn ℝ ∞ a J) (haS : MapsTo a J S)
    (hga : ∀ t ∈ J, g (a t) = t) :
    ∃ e : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin n) × ℝ),
      e.source ⊆ S ∧ a 0 ∈ e.source ∧ e (a 0) = (0,0) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ x ∈ e.source, (e x).2 = g x) ∧
      (∀ᶠ t in 𝓝 (0:ℝ), a t ∈ e.source ∧ e (a t) = (0,t)) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have ha0 := ha.contDiffAt (hJ.mem_nhds h0J)
  have hg0 := hg.contDiffAt (hS.mem_nhds (haS h0J))
  let v := deriv a 0
  let d := fderiv ℝ g (a 0)
  have hav : HasDerivAt a v 0 := (ha0.differentiableAt (by simp)).hasDerivAt
  have hgd : HasFDerivAt g d (a 0) := (hg0.differentiableAt (by simp)).hasFDerivAt
  have hga' : g ∘ a =ᶠ[𝓝 (0:ℝ)] id := by
    filter_upwards [hJ.mem_nhds h0J] with t ht
    exact hga t ht
  have hv : d v = 1 := ((hgd.comp_hasDerivAt 0 hav).congr_of_eventuallyEq hga'.symm).unique
    (hasDerivAt_id 0)
  obtain ⟨b,hbs,hba⟩ := Poincare4D.H1.Handle.htp2_smooth_representative a hJ ha h0J
  let γ : ℝ → E := fun t => b (t-1)
  have hγs : ContDiff ℝ ∞ γ := hbs.comp (contDiff_id.sub contDiff_const)
  have hγ1 : γ 1 = a 0 := by simpa [γ] using hba.self_of_nhds
  have hγd : deriv γ 1 = v := by
    have hb0 : HasDerivAt b v (0:ℝ) := hav.congr_of_eventuallyEq hba
    have hb1 : HasDerivAt b v ((1:ℝ)-1) := by simpa only [sub_self] using hb0
    have hshift : HasDerivAt (fun t : ℝ => t-1) 1 1 :=
      (hasDerivAt_id (1:ℝ)).sub_const 1
    have hγat : HasDerivAt γ v 1 := by
      have hh := hb1.scomp (h := fun t : ℝ => t - 1) (1:ℝ) hshift
      rw [one_smul] at hh
      convert hh using 1
      rfl
    exact hγat.deriv
  obtain ⟨φ,r,hr,hφ,hφi,hφ0,_,hφaxis⟩ :=
    endpoint_parameter_straightening hγs hγ1 hγd d hv (R := 1) zero_lt_one
  let a' : ℝ → E := fun t => a 0 + t • v
  have ha'_eq : a' =ᶠ[𝓝 (0:ℝ)] φ ∘ a := by
    filter_upwards [ball_mem_nhds (0:ℝ) hr,hba] with t ht hbt
    have ht' : t+1 ∈ ball (1:ℝ) r := by
      simpa only [mem_ball,Real.dist_eq,add_sub_cancel_right,sub_zero] using ht
    have h := hφaxis (t+1) ht'
    simp only [γ,add_sub_cancel_right,hbt] at h
    exact h.symm
  obtain ⟨J',hJ'sub,hJ',h0J'⟩ := _root_.mem_nhds_iff.mp (inter_mem (hJ.mem_nhds h0J) ha'_eq)
  let S' := φ.symm ⁻¹' S
  let g' := g ∘ φ.symm
  have hS' : IsOpen S' := hS.preimage φ.symm.continuous
  have hg' : ContDiffOn ℝ ∞ g' S' :=
    hg.comp hφi.contDiffOn (fun _ hx => hx)
  have ha'S' : MapsTo a' J' S' := by
    intro t ht
    have h := hJ'sub ht
    change φ.symm (a' t) ∈ S
    rw [show a' t = φ (a t) from h.2,φ.symm_apply_apply]
    exact haS h.1
  have hga'' : ∀ t ∈ J', g' (a' t) = t := by
    intro t ht
    have h := hJ'sub ht
    change g (φ.symm (a' t)) = t
    rw [show a' t = φ (a t) from h.2,φ.symm_apply_apply]
    exact hga t h.1
  have ha's : ContDiff ℝ ∞ a' := contDiff_const.add (contDiff_id.smul contDiff_const)
  obtain ⟨e,heS,he0,hec,hes,hei,hel,hea⟩ :=
    level_product_chart n hn hS' hg' hJ' h0J' ha's.contDiffOn ha'S' hga''
  let f := φ.toOpenPartialHomeomorph.trans e
  have hsource (x : E) (hx : x ∈ f.source) : φ x ∈ e.source := hx.2
  have h0e : a' 0 = φ (a 0) := ha'_eq.self_of_nhds
  have h0f : a 0 ∈ f.source := by
    refine ⟨mem_univ _,?_⟩
    change φ (a 0) ∈ e.source
    rw [← h0e]
    exact he0
  refine ⟨f,?_,h0f,?_,?_,?_,?_,?_⟩
  · intro x hx
    have he := heS (hsource x hx)
    change φ.symm (φ x) ∈ S at he
    simpa only [φ.symm_apply_apply] using he
  · change e (φ (a 0)) = (0,0)
    rw [← h0e,hec]
  · exact hes.comp hφ.contDiffOn (fun x hx => hsource x hx)
  · exact hφi.comp_contDiffOn (hei.mono (fun _ hz => hz.1))
  · intro x hx
    change (e (φ x)).2 = g x
    simpa only [g',Function.comp_apply,φ.symm_apply_apply] using hel (φ x) (hsource x hx)
  · filter_upwards [hea,ha'_eq] with t ht he
    change a' t = φ (a t) at he
    rw [he] at ht
    exact ⟨⟨mem_univ _,ht.1⟩,ht.2⟩
end ARC
