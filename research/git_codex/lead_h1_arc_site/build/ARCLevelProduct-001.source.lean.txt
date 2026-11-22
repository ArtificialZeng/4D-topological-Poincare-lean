import ARCTransportStatements
noncomputable section
open Set Function Metric Filter Topology
open scoped ContDiff
namespace ARC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Split the derivative of a scalar coordinate using the prescribed axis tangent. -/
theorem level_linear_split (d : E →L[ℝ] ℝ) (v : E) (hv : d v = 1) (n : ℕ)
    (hn : Module.finrank ℝ E = n + 1) :
    ∃ (K : E →L[ℝ] EuclideanSpace ℝ (Fin n))
      (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ),
      (L : E →L[ℝ] _) = K.prod d ∧ K v = 0 := by
  let d₀ := d.toLinearMap
  have hd₀ : d₀ ≠ 0 := by
    intro h
    have he := DFunLike.congr_fun h v
    change d v = 0 at he
    rw [hv] at he
    exact one_ne_zero he
  have hkdim : Module.finrank ℝ d₀.ker = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hd₀
    rw [hn] at h
    simpa using Nat.add_right_cancel h
  let J := LinearEquiv.ofFinrankEq d₀.ker (EuclideanSpace ℝ (Fin n)) hkdim
  let Q : E →ₗ[ℝ] d₀.ker :=
    (LinearMap.id - d₀.smulRight v).codRestrict d₀.ker (fun x => by
      change d (x - d x • v) = 0
      simp [hv])
  let K : E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (J.toLinearMap.comp Q).toContinuousLinearMap
  have hQ (x : E) : (Q x).val = x - d x • v := rfl
  have hK (x : E) : K x = J (Q x) := rfl
  have hKv : K v = 0 := by
    have hz : Q v = 0 := Subtype.ext (by rw [hQ,hv,one_smul,sub_self]; rfl)
    rw [hK,hz,map_zero]
  have hb : Bijective (K.prod d) := by
    constructor
    · intro x y he
      have hd : d x = d y := congrArg Prod.snd he
      have hq : Q x = Q y := J.injective (congrArg Prod.fst he)
      have h := congrArg Subtype.val hq
      change x - d x • v = y - d y • v at h
      rw [hd] at h
      exact sub_left_injective h
    · rintro ⟨y,s⟩
      let u := J.symm y
      have hu : d u.val = 0 := u.property
      refine ⟨u.val + s • v,Prod.ext ?_ ?_⟩
      · change K (u.val + s • v) = y
        rw [map_add,map_smul,hKv,smul_zero,add_zero,hK]
        have hqu : Q u.val = u := Subtype.ext (by rw [hQ,hu,zero_smul,sub_zero])
        rw [hqu,J.apply_symm_apply]
      · change d (u.val + s • v) = s
        simp [hu,hv]
  let L := (LinearEquiv.ofBijective (K.prod d).toLinearMap hb).toContinuousLinearEquiv
  exact ⟨K,L,rfl,hKv⟩

/-- Local product coordinates for a regular height, with the given time
coordinate on the entire germ of the prescribed axis. -/
theorem level_product_chart (n : ℕ) (hn : Module.finrank ℝ E = n + 1)
    {g : E → ℝ} {S : Set E} (hS : IsOpen S) (hg : ContDiffOn ℝ ∞ g S)
    {a : ℝ → E} {J : Set ℝ} (hJ : IsOpen J) (h0J : (0:ℝ) ∈ J)
    (ha : ContDiffOn ℝ ∞ a J) (haS : MapsTo a J S)
    (hga : ∀ t ∈ J, g (a t) = t) :
    ∃ e : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin n) × ℝ),
      e.source ⊆ S ∧ a 0 ∈ e.source ∧ e (a 0) = (0,0) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ x ∈ e.source, (e x).2 = g x) ∧
      (∀ᶠ t in 𝓝 (0:ℝ), a t ∈ e.source ∧ e (a t) = (0,t)) := by
  have ha0 := ha.contDiffAt (hJ.mem_nhds h0J)
  have hg0 := hg.contDiffAt (hS.mem_nhds (haS h0J))
  let d := fderiv ℝ g (a 0)
  let v := deriv a 0
  have hav : HasDerivAt a v 0 := (ha0.differentiableAt (by simp)).hasDerivAt
  have hgd : HasFDerivAt g d (a 0) := (hg0.differentiableAt (by simp)).hasFDerivAt
  have hga' : g ∘ a =ᶠ[𝓝 (0:ℝ)] id := by
    filter_upwards [hJ.mem_nhds h0J] with t ht
    exact hga t ht
  have hv : d v = 1 := ((hgd.comp_hasDerivAt 0 hav).congr_of_eventuallyEq hga'.symm).unique
    (hasDerivAt_id 0)
  obtain ⟨K,L,hL,hKv⟩ := level_linear_split d v hv n hn
  let F : E → EuclideanSpace ℝ (Fin n) × ℝ := fun x => (K (x - a (g x)),g x)
  let T := S ∩ g ⁻¹' J
  have hT : IsOpen T := hg.continuousOn.isOpen_inter_preimage hS hJ
  have hT0 : a 0 ∈ T := ⟨haS h0J,by rw [mem_preimage,hga 0 h0J]; exact h0J⟩
  have hF : ContDiffOn ℝ ∞ F T := by
    have hgT := hg.mono (s := S) (t := T) inter_subset_left
    have haT : ContDiffOn ℝ ∞ (a ∘ g) T := ha.comp hgT (fun _ hx => hx.2)
    exact (K.contDiff.comp_contDiffOn (contDiffOn_id.sub haT)).prodMk hgT
  have hD : HasFDerivAt F (L : E →L[ℝ] _) (a 0) := by
    have ha' : HasFDerivAt a (ContinuousLinearMap.toSpanSingleton ℝ v) (g (a 0)) := by
      rw [hga 0 h0J]
      exact hav.hasFDerivAt
    have hf' := (K.hasFDerivAt.comp (a 0) ((hasFDerivAt_id (a 0)).sub
      (ha'.comp (a 0) hgd))).prodMk hgd
    rw [hL]
    convert hf' using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro x
      change (K x,d x) = (K (x - d x • v), d x)
      simp [hKv]
  let e₀ := (hF.contDiffAt (hT.mem_nhds hT0)).toOpenPartialHomeomorph F hD (by simp)
  have he₀ : a 0 ∈ e₀.source := ContDiffAt.mem_toOpenPartialHomeomorph_source ..
  have hnear : {x | ∃ D : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ,
      (D : E →L[ℝ] _) = fderiv ℝ F x} ∈ 𝓝 (a 0) := by
    have hcont := (hF.contDiffAt (hT.mem_nhds hT0)).continuousAt_fderiv (by simp)
    exact hcont.preimage_mem_nhds (hD.fderiv.symm ▸ L.nhds)
  obtain ⟨V,hVsub,hV,hV0⟩ := _root_.mem_nhds_iff.mp (inter_mem (hT.mem_nhds hT0) hnear)
  let e := e₀.restr V
  have heSrc : e.source = e₀.source ∩ V := by rw [OpenPartialHomeomorph.restr_source,hV.interior_eq]
  have heS : e.source ⊆ T := fun x hx => (hVsub ((heSrc ▸ hx).2)).1
  have he0 : a 0 ∈ e.source := heSrc.symm ▸ ⟨he₀,hV0⟩
  have heAxis : ∀ t ∈ J, e (a t) = (0,t) := by
    intro t ht
    change (K (a t - a (g (a t))),g (a t)) = (0,t)
    simp [hga t ht]
  refine ⟨e,heS.trans inter_subset_left,he0,heAxis 0 h0J,hF.mono heS,?_,fun _ _ => rfl,?_⟩
  · intro y hy
    have hx := e.map_target hy
    obtain ⟨D,hDeq⟩ := (hVsub ((heSrc ▸ hx).2)).2
    have hs := hF.contDiffAt (hT.mem_nhds (heS hx))
    have hd := (hs.differentiableAt (by simp)).hasFDerivAt
    rw [← hDeq] at hd
    exact (e.contDiffAt_symm hy hd hs).contDiffWithinAt
  · have hpre := ha0.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he0)
    filter_upwards [hpre,hJ.mem_nhds h0J] with t ht htJ
    exact ⟨ht,heAxis t htJ⟩
end ARC
