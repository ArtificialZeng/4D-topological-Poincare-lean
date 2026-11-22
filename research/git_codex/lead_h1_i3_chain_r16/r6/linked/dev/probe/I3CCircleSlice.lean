import I3CSublevelInterval
import I3CPlanarArcCap
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I3C
open DifferentialGeometry.Topology

private theorem component_isConnected_of_mem {A : Type*} [TopologicalSpace A]
    {S : Set A} {p : A} (hp : p ∈ S) : IsConnected (connectedComponentIn S p) :=
  ⟨⟨p,mem_connectedComponentIn hp⟩,isPreconnected_connectedComponentIn⟩

/-- The closed-disk slice of a transverse regular circle consists of
ordinary intervals at every component meeting the unit circle. -/
theorem circle_slice_component_arc {γ : ℝ → Disk 2}
    (hγ : ContDiff ℝ ∞ γ) (hPer : Periodic γ 1)
    (hInj : ∀ a, InjOn γ (Ico a (a+1)))
    (hTrans : ∀ t, ‖γ t‖ = 1 → deriv (fun r => ‖γ r‖^2) t ≠ 0)
    {p : Disk 2} (hp : p ∈ range γ ∩ cutCircle) :
    ∃ α : unitInterval → Disk 2, IsEmbedding α ∧
      range α = connectedComponentIn (range γ ∩ cutDisk) p ∧
      α 0 ∈ cutCircle ∧ α 1 ∈ cutCircle ∧
      ∀ t, t ≠ 0 → t ≠ 1 → α t ∈ cutBall := by
  let q (t : ℝ) := ‖γ t‖^2
  have hOut : ∃ t, 1 < ‖γ t‖ := by
    by_contra! h
    obtain ⟨t,he⟩ := hp.1
    have hn : ‖γ t‖ = 1 := he.symm ▸ mem_sphere_zero_iff_norm.mp hp.2
    have hm : IsLocalMax q t := Filter.Eventually.of_forall (fun u => by
      dsimp [q]
      rw [hn]
      nlinarith [h u,norm_nonneg (γ u)])
    exact hTrans t hn hm.deriv_eq_zero
  obtain ⟨t₀,ht₀⟩ := hOut
  let g (t : ℝ) := γ (t₀+t)
  have hg : ContDiff ℝ ∞ g := hγ.comp (contDiff_const.add contDiff_id)
  have hgp : Periodic g 1 := fun t => by change γ (t₀+(t+1)) = γ (t₀+t); rw [← add_assoc,hPer]
  have hgi : InjOn g (Ioo 0 1) := by
    intro x hx y hy he
    change γ (t₀+x) = γ (t₀+y) at he
    exact add_left_cancel (hInj t₀ ⟨by linarith [hx.1],by linarith [hx.2]⟩
      ⟨by linarith [hy.1],by linarith [hy.2]⟩ he)
  have hRange : range g = range γ := by
    ext z; constructor
    · rintro ⟨t,rfl⟩; exact ⟨t₀+t,rfl⟩
    · rintro ⟨t,rfl⟩
      exact ⟨t-t₀,by unfold g; congr 1; ring⟩
  let Q (t : ℝ) := ‖g t‖^2
  have hQ : ContDiff ℝ ∞ Q := (contDiff_norm_sq ℝ).comp hg
  have hQreg (t : ℝ) (ht : ‖g t‖ = 1) : deriv Q t ≠ 0 := by
    have hqC : ContDiff ℝ ∞ q := (contDiff_norm_sq ℝ).comp hγ
    have hd := (hqC.differentiable (by simp) (t₀+t)).hasDerivAt
    have he := (hd.comp t ((hasDerivAt_id t).const_add t₀)).deriv
    have hEq : deriv Q t = deriv q (t₀+t) := by
      change deriv (q ∘ (fun r : ℝ => t₀+r)) t = _
      simpa using he
    rw [hEq]
    exact hTrans _ ht
  let L := range γ ∩ cutDisk
  let C := connectedComponentIn L p
  have hpL : p ∈ L := ⟨hp.1,sphere_subset_closedBall hp.2⟩
  have hL : IsCompact L := by
    have hR : IsCompact (range γ) := by
      rw [← hPer.image_Icc (by norm_num : (0:ℝ) < 1) 0,zero_add]
      exact isCompact_Icc.image hγ.continuous
    exact hR.inter_right isClosed_closedBall
  let _ : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have hC : IsCompact C := by
    change IsCompact (connectedComponentIn L p)
    rw [connectedComponentIn_eq_image hpL]
    exact (isClosed_connectedComponent (x := (⟨p,hpL⟩ : L))).isCompact.image continuous_subtype_val
  have hConn : IsConnected C := component_isConnected_of_mem hpL
  let A := Icc (0:ℝ) 1 ∩ g ⁻¹' C
  have hA : IsCompact A := isCompact_Icc.inter_right (hC.isClosed.preimage hg.continuous)
  have hAI : A ⊆ Ioo 0 1 := by
    rintro t ⟨ht,hgt⟩
    have hNorm := mem_closedBall_zero_iff.mp (connectedComponentIn_subset L p hgt).2
    constructor
    · apply lt_of_le_of_ne ht.1
      rintro rfl
      exact ht₀.not_ge (by simpa [g] using hNorm)
    · apply lt_of_le_of_ne ht.2
      intro he
      subst t
      have hm : g (1:ℝ) = g 0 := by simpa using hgp 0
      rw [hm] at hNorm
      exact ht₀.not_ge (by simpa [g] using hNorm)
  let k (t : A) : C := ⟨g t.val,t.property.2⟩
  have hk : Continuous k := (hg.continuous.comp continuous_subtype_val).subtype_mk _
  have hKi : Injective k := fun t u h =>
    Subtype.ext (hgi (hAI t.property) (hAI u.property) (congrArg Subtype.val h))
  have hKs : Surjective k := by
    intro x
    have hR : x.val ∈ range γ := (connectedComponentIn_subset L p x.property).1
    rw [← hRange,← hgp.image_Icc (by norm_num : (0:ℝ) < 1) 0,zero_add] at hR
    obtain ⟨t,ht,he⟩ := hR
    exact ⟨⟨t,ht,show g t ∈ C from he.symm ▸ x.property⟩,Subtype.ext he⟩
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let kE := Equiv.ofBijective k ⟨hKi,hKs⟩
  let kH : A ≃ₜ C := Continuous.homeoOfEquivCompactToT2 (f := kE) (show Continuous kE from hk)
  let _ : ConnectedSpace C := isConnected_iff_connectedSpace.mp hConn
  have hAC : IsConnected A := by
    let _ : ConnectedSpace A := kH.connectedSpace_iff.mpr inferInstance
    exact isConnected_iff_connectedSpace.mpr inferInstance
  have hb : BddBelow A := ⟨0,fun _ ht => (hAI ht).1.le⟩
  have ht : BddAbove A := ⟨1,fun _ ha => (hAI ha).2.le⟩
  let l := sInf A
  let r := sSup A
  have hl : l ∈ A := hA.isClosed.csInf_mem hAC.nonempty hb
  have hr : r ∈ A := hA.isClosed.csSup_mem hAC.nonempty ht
  have hIntervals : A = Icc l r := by
    apply Subset.antisymm
    · exact fun x hx => ⟨csInf_le hb hx,le_csSup ht hx⟩
    · exact hAC.2.Icc_subset hl hr
  have hAttach {t : ℝ} (htA : t ∈ A) {K : Set ℝ} (hK : IsConnected K) (htK : t ∈ K)
      (hKI : K ⊆ Ioo 0 1) (hNorm : ∀ u ∈ K, ‖g u‖ ≤ 1) : K ⊆ A := by
    have hc := hK.image g hg.continuous.continuousOn
    have hMaps : g '' K ⊆ L := by
      rintro _ ⟨u,hu,rfl⟩
      exact ⟨hRange ▸ mem_range_self _,mem_closedBall_zero_iff.mpr (hNorm _ hu)⟩
    have hSub := hc.2.subset_connectedComponentIn (mem_image_of_mem g htK) hMaps
    rw [← connectedComponentIn_eq htA.2] at hSub
    exact fun u hu => ⟨Ioo_subset_Icc_self (hKI hu),hSub (mem_image_of_mem _ hu)⟩
  have hNear (t : ℝ) (htA : t ∈ A) (hn : ‖g t‖ < 1) : A ∈ 𝓝 t := by
    let U := Ioo (0:ℝ) 1 ∩ {u | ‖g u‖ < 1}
    have hU : IsOpen U := isOpen_Ioo.inter (isOpen_lt hg.continuous.norm continuous_const)
    obtain ⟨ε,hε,hεU⟩ := Metric.isOpen_iff.mp hU t ⟨hAI htA,hn⟩
    exact mem_of_superset (ball_mem_nhds _ hε)
      (hAttach htA ((convex_ball _ _).isConnected (nonempty_ball.mpr hε))
        (mem_ball_self hε) (fun u hu => (hεU hu).1) (fun u hu => (hεU hu).2.le))
  have hLNorm : ‖g l‖ = 1 := by
    have hbL := mem_closedBall_zero_iff.mp (connectedComponentIn_subset L p hl.2).2
    refine le_antisymm hbL (le_of_not_gt ?_)
    intro hn
    have hI := isOpen_Ioo.mem_nhds (hAI hl)
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hNear l hl hn)
    have hb' : l-ε/2 ∈ ball l ε := by rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith
    have h := csInf_le hb (hball hb')
    linarith
  have hRNorm : ‖g r‖ = 1 := by
    have hbR := mem_closedBall_zero_iff.mp (connectedComponentIn_subset L p hr.2).2
    refine le_antisymm hbR (le_of_not_gt ?_)
    intro hn
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hNear r hr hn)
    have hb' : r+ε/2 ∈ ball r ε := by rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith
    have h := le_csSup ht (hball hb')
    linarith
  have hlt : l < r := by
    refine lt_of_le_of_ne (le_csSup ht hl) ?_
    intro e
    obtain ⟨K,hK,hlK,⟨u,hu,huNe⟩,hKU⟩ := connected_sublevel_at_crossing hQ
      (hQreg l hLNorm) isOpen_Ioo (hAI hl)
    have he : Q l = 1 := by simp [Q,hLNorm]
    have hSub := hAttach hl hK hlK (fun _ hx => (hKU hx).1)
      (fun x hx => by
        have hh := (hKU hx).2
        change Q x ≤ Q l at hh
        rw [he] at hh
        dsimp [Q] at hh
        nlinarith [norm_nonneg (g x)])
    have huA : u ∈ Icc l r := hIntervals ▸ hSub hu
    exact huNe (le_antisymm (e.symm ▸ huA.2) huA.1)
  have hStrict (t : ℝ) (ht' : t ∈ Ioo l r) : ‖g t‖ < 1 := by
    have htA : t ∈ A := hIntervals.symm ▸ Ioo_subset_Icc_self ht'
    have hNorm := mem_closedBall_zero_iff.mp (connectedComponentIn_subset L p htA.2).2
    apply lt_of_le_of_ne hNorm
    intro h
    have hMax : IsLocalMax Q t := by
      filter_upwards [isOpen_Ioo.mem_nhds ht'] with u hu
      have huA : u ∈ A := hIntervals.symm ▸ Ioo_subset_Icc_self hu
      have hv := mem_closedBall_zero_iff.mp (connectedComponentIn_subset L p huA.2).2
      dsimp [Q]
      rw [h]
      nlinarith [norm_nonneg (g u)]
    exact hQreg t h hMax.deriv_eq_zero
  let a (u : unitInterval) := l+(r-l)*u.val
  have ha : Continuous a := continuous_const.add (continuous_const.mul continuous_subtype_val)
  have hMap (u : unitInterval) : a u ∈ Icc l r := by
    constructor <;> dsimp [a] <;> nlinarith [u.property.1,u.property.2,sub_pos.mpr hlt]
  have haR : range a = Icc l r := by
    apply Subset.antisymm (range_subset_iff.mpr hMap)
    intro t ht'
    have hgap : 0 < r-l := sub_pos.mpr hlt
    let u : unitInterval := ⟨(t-l)/(r-l),div_nonneg (sub_nonneg.mpr ht'.1) hgap.le,
      (div_le_one hgap).mpr (sub_le_sub_right ht'.2 l)⟩
    refine ⟨u,?_⟩
    change l+(r-l)*((t-l)/(r-l)) = t
    field_simp [hgap.ne'] <;> ring
  let α := g ∘ a
  have hInjα : Injective α := by
    intro u v h
    have ht₁ := hAI (hIntervals.symm ▸ hMap u)
    have ht₂ := hAI (hIntervals.symm ▸ hMap v)
    have hh := hgi ht₁ ht₂ h
    apply Subtype.ext
    exact (mul_right_inj' (sub_ne_zero.mpr hlt.ne')).mp (add_left_cancel hh)
  have hImage : range α = C := by
    rw [show α = g ∘ a from rfl,range_comp,haR,← hIntervals]
    apply Subset.antisymm
    · rintro _ ⟨u,hu,rfl⟩; exact hu.2
    · intro x hx
      obtain ⟨u,he⟩ := hKs ⟨x,hx⟩
      exact ⟨u.val,u.property,congrArg Subtype.val he⟩
  refine ⟨α,((hg.continuous.comp ha).isClosedEmbedding hInjα).isEmbedding,hImage,?_,?_,?_⟩
  · apply mem_sphere_zero_iff_norm.mpr
    have h0 : a 0 = l := by simp [a]
    change ‖g (a 0)‖ = 1
    rwa [h0]
  · apply mem_sphere_zero_iff_norm.mpr
    have h1 : a 1 = r := by simp [a]
    change ‖g (a 1)‖ = 1
    rwa [h1]
  · intro u h0 h1
    have h0' : 0 < u.val := lt_of_le_of_ne u.property.1 (fun e => h0 (Subtype.ext e.symm))
    have h1' : u.val < 1 := lt_of_le_of_ne u.property.2 (fun e => h1 (Subtype.ext e))
    apply mem_ball_zero_iff.mpr
    exact hStrict (a u) (by
      constructor <;> dsimp [a] <;> nlinarith [mul_pos (sub_pos.mpr hlt) h0',
        mul_pos (sub_pos.mpr hlt) (sub_pos.mpr h1')])

end Poincare4D.H1.Handle.I3C
