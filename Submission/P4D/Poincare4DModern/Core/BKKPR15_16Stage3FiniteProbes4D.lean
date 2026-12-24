import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3MixedStripCollars4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Finite generic-immersion probes extracted from the actual locally finite
sheet and Whitney-arc families on a predetermined compact control carrier.
The probes are not supplied as additional geometric hypotheses. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section ActualSheets
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  (S : Stage2BalancedDETData P δ)

/-- Proper control supplies a compact carrier in advance of choosing an
actual Whitney disc: any set with the prescribed control diameter meeting
the chosen anchor lies in this carrier. -/
theorem stage3_exists_compact_probe_carrier
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (δW : ControlRadius) (x : M) :
    ∃ U : Set M, IsCompact U ∧
      ∀ A : Set M, x ∈ A → HasControlDiameter r δW A → A ⊆ U := by
  letI : ProperSpace HalfLine := ProperSpace.of_isClosed (s := Set.Ici (0:ℝ)) isClosed_Ici
  let U := r ⁻¹' Metric.closedBall (r x) (δW (r x))
  have hp : IsProperMap r := isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r,P.proper_r⟩
  refine ⟨U, hp.isCompact_preimage (isCompact_closedBall _ _), fun A hx hsmall y hy => ?_⟩
  change dist (r y) (r x) ≤ δW (r x)
  rw [dist_comm]; exact (hsmall x hx y hy).le

private lemma stage3_sphere_local_coord_unit (u : SphereS2) :
    sphereLocalCoord4D u ∈ Metric.closedBall (0 : Euc 2) 1 := by
  have hsq : u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u.1
    rw [mem_sphere_zero_iff_norm.mp u.2, one_pow, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs,sq_abs] using h.symm
  rw [mem_closedBall_zero_iff]
  unfold sphereLocalCoord4D
  split_ifs with hz
  · let a : Euc 2 := WithLp.toLp 2 ![u.1 0 / (1 + u.1 2),u.1 1 / (1 + u.1 2)]
    change ‖a‖ ≤ 1
    have hq : ‖a‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        Real.norm_eq_abs, sq_abs]
      have hd : (1 + u.1 2) ^ 2 > 0 := by positivity
      rw [div_pow,div_pow,← add_div,div_le_iff₀ hd]
      nlinarith
    nlinarith [norm_nonneg a]
  · have hz' : u.1 2 < 0 := lt_of_not_ge hz
    let a : Euc 2 := WithLp.toLp 2 ![u.1 0 / (1 - u.1 2),-(u.1 1 / (1 - u.1 2))]
    change ‖a‖ ≤ 1
    have hq : ‖a‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        Real.norm_eq_abs, sq_abs, neg_sq]
      have hd : (1 - u.1 2) ^ 2 > 0 := sq_pos_of_pos (by linarith)
      rw [div_pow,div_pow,← add_div,div_le_iff₀ hd]
      nlinarith
    nlinarith [norm_nonneg a]

private def stage3ProbeSurface (i : ι) (j : Fin 3) : Euc 2 → M :=
  if j = 0 then discCoreMap4D (S.F₁ i)
  else if j = 1 then (fun u => (S.G₁ i).extMap (sphereS2HemispherePlus u,0))
  else fun u => (S.G₁ i).extMap (sphereS2HemisphereMinusOriented u,0)

private lemma stage3ProbeSurface_smooth (i : ι) (j : Fin 3) :
    ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (stage3ProbeSurface S i j) := by
  fin_cases j
  · change ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (S.F₁ i))
    exact (S.F₁ i).contMDiff_extMap.comp
      (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  · change ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
      (fun u => (S.G₁ i).extMap (sphereS2HemispherePlus u,0))
    exact (S.G₁ i).contMDiff_extMap.comp (contDiff_sphereS2HemispherePlus.prodMk contDiff_const).contMDiff
  · change ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
      (fun u => (S.G₁ i).extMap (sphereS2HemisphereMinusOriented u,0))
    exact (S.G₁ i).contMDiff_extMap.comp (contDiff_sphereS2HemisphereMinusOriented.prodMk contDiff_const).contMDiff

/-- A compact carrier meets only finitely many original disc/sphere
framing images. Enumerate one smooth map for each such disc and two
hemisphere maps for each such sphere. Every actual local core map at a
point in the carrier is one of these enumerated maps, with its relevant
parameter in the *closed unit disk* of the genericity theorem. -/
theorem exists_stage3_finite_surface_probes {U : Set M} (hU : IsCompact U) :
    ∃ (m : ℕ) (surf : Fin m → Euc 2 → M),
      (∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf j)) ∧
      (∀ i (x : ClosedD2), (S.F₁ i).core x ∈ U →
        ∃ j, surf j = discCoreMap4D (S.F₁ i) ∧ x.1 ∈ Metric.closedBall (0 : Euc 2) 1) ∧
      (∀ i (u : SphereS2), (S.G₁ i).core u ∈ U →
        ∃ j, surf j = sphereLocalCoreMap4D (S.G₁ i) u ∧
          sphereLocalCoord4D u ∈ Metric.closedBall (0 : Euc 2) 1) := by
  classical
  let J : Set ι := {i | ((Set.range (S.F₁ i).framing ∪ Set.range (S.G₁ i).framing) ∩ U).Nonempty}
  have hJ : J.Finite := S.FG_lf.finite_nonempty_inter_compact hU
  letI : Finite J := hJ.to_subtype
  letI : Fintype J := Fintype.ofFinite J
  let m := Fintype.card (J × Fin 3)
  let e : Fin m ≃ J × Fin 3 := (Fintype.equivFin _).symm
  let surf (j : Fin m) := stage3ProbeSurface S (e j).1.1 (e j).2
  refine ⟨m,surf,fun j => stage3ProbeSurface_smooth S _ _, ?_, ?_⟩
  · intro i x hx
    have hi : i ∈ J := ⟨(S.F₁ i).core x,Or.inl ((S.F₁ i).range_core_subset ⟨x,rfl⟩),hx⟩
    refine ⟨e.symm (⟨i,hi⟩,0),?_,x.2⟩
    change stage3ProbeSurface S (e (e.symm (⟨i,hi⟩,0))).1.1
      (e (e.symm (⟨i,hi⟩,0))).2 = _
    rw [e.apply_symm_apply]
    rfl
  · intro i u hu
    have hi : i ∈ J := ⟨(S.G₁ i).core u,Or.inr ((S.G₁ i).range_core_subset ⟨u,rfl⟩),hu⟩
    by_cases hz : 0 ≤ u.1 2
    · refine ⟨e.symm (⟨i,hi⟩,1),?_,stage3_sphere_local_coord_unit u⟩
      change stage3ProbeSurface S (e (e.symm (⟨i,hi⟩,1))).1.1
        (e (e.symm (⟨i,hi⟩,1))).2 = _
      rw [e.apply_symm_apply]
      funext v
      change (S.G₁ i).extMap (sphereS2HemispherePlus v,0) = _
      simp [sphereLocalCoreMap4D,sphereLocalParam4D,hz]
    · refine ⟨e.symm (⟨i,hi⟩,2),?_,stage3_sphere_local_coord_unit u⟩
      change stage3ProbeSurface S (e (e.symm (⟨i,hi⟩,2))).1.1
        (e (e.symm (⟨i,hi⟩,2))).2 = _
      rw [e.apply_symm_apply]
      funext v
      change (S.G₁ i).extMap (sphereS2HemisphereMinusOriented v,0) = _
      simp [sphereLocalCoreMap4D,sphereLocalParam4D,hz]

private lemma stage3_finite_FF_pairs (i j : ι) :
    {p : ClosedD2 × ClosedD2 | (i,p.1) ≠ (j,p.2) ∧ (S.F₁ i).core p.1 = (S.F₁ j).core p.2}.Finite := by
  by_cases h : i = j
  · subst j; simpa using (S.FF_self_balanced i).1
  · have heq : {p : ClosedD2 × ClosedD2 | (i,p.1) ≠ (j,p.2) ∧ (S.F₁ i).core p.1 = (S.F₁ j).core p.2} =
        {p : ClosedD2 × ClosedD2 | (S.F₁ i).core p.1 = (S.F₁ j).core p.2} := by
      ext p; constructor
      · exact And.right
      · intro hp; exact ⟨fun hh => h (congrArg Prod.fst hh),hp⟩
    rw [heq]; exact (S.FF_ne_balanced i j h).1

private lemma stage3_finite_GG_pairs (i j : ι) :
    {p : SphereS2 × SphereS2 | (i,p.1) ≠ (j,p.2) ∧ (S.G₁ i).core p.1 = (S.G₁ j).core p.2}.Finite := by
  by_cases h : i = j
  · subst j; simpa using (S.dual_self_balanced i).1
  · have heq : {p : SphereS2 × SphereS2 | (i,p.1) ≠ (j,p.2) ∧ (S.G₁ i).core p.1 = (S.G₁ j).core p.2} =
        {p : SphereS2 × SphereS2 | (S.G₁ i).core p.1 = (S.G₁ j).core p.2} := by
      ext p; constructor
      · exact And.right
      · intro hp; exact ⟨fun hh => h (congrArg Prod.fst hh),hp⟩
    rw [heq]; exact (S.dual_off_diag_balanced i j h).1

private lemma stage3_finite_FG_pairs (i j : ι) :
    {p : ClosedD2 × SphereS2 | (S.F₁ i).core p.1 = (S.G₁ j).core p.2}.Finite := by
  by_cases h : i = j
  · subst j
    refine ((S.diag_rest_balanced i).1.union (Set.finite_singleton (S.diag_dual_pt i).1)).subset ?_
    intro p hp
    by_cases he : p = (S.diag_dual_pt i).1
    · exact Or.inr he
    · exact Or.inl ⟨hp,he⟩
  · exact (S.off_diag_balanced i j h).1

/-- Every old double point of the actual sheet families in a compact carrier
belongs to a finite probe set. The point set includes all mixed, disc-disc,
sphere-sphere, and self-intersections, including the distinguished duals. -/
theorem exists_stage3_finite_double_point_probes {U : Set M} (hU : IsCompact U) :
    ∃ Z : Set M, Z.Finite ∧
      ∀ a b : SheetDom ι, a ≠ b → sheetCore S.F₁ S.G₁ a = sheetCore S.F₁ S.G₁ b →
        sheetCore S.F₁ S.G₁ a ∈ U → sheetCore S.F₁ S.G₁ a ∈ Z := by
  classical
  let J : Set ι := {i | ((Set.range (S.F₁ i).framing ∪ Set.range (S.G₁ i).framing) ∩ U).Nonempty}
  have hJ : J.Finite := S.FG_lf.finite_nonempty_inter_compact hU
  let A (ij : ι × ι) : Set M :=
    ((fun p : ClosedD2 × ClosedD2 => (S.F₁ ij.1).core p.1) ''
      {p | (ij.1,p.1) ≠ (ij.2,p.2) ∧ (S.F₁ ij.1).core p.1 = (S.F₁ ij.2).core p.2}) ∪
    ((fun p : SphereS2 × SphereS2 => (S.G₁ ij.1).core p.1) ''
      {p | (ij.1,p.1) ≠ (ij.2,p.2) ∧ (S.G₁ ij.1).core p.1 = (S.G₁ ij.2).core p.2}) ∪
    ((fun p : ClosedD2 × SphereS2 => (S.F₁ ij.1).core p.1) ''
      {p | (S.F₁ ij.1).core p.1 = (S.G₁ ij.2).core p.2})
  let Z := ⋃ ij ∈ J ×ˢ J, A ij
  refine ⟨Z,(hJ.prod hJ).biUnion (fun ij _ => ?_),?_⟩
  · exact (((stage3_finite_FF_pairs S ij.1 ij.2).image _).union
        ((stage3_finite_GG_pairs S ij.1 ij.2).image _)).union
        ((stage3_finite_FG_pairs S ij.1 ij.2).image _)
  · intro a b hne heq hU
    have hF (i : ι) (x : ClosedD2) (hx : (S.F₁ i).core x ∈ U) : i ∈ J :=
      ⟨_, Or.inl ((S.F₁ i).range_core_subset ⟨x,rfl⟩),hx⟩
    have hG (i : ι) (x : SphereS2) (hx : (S.G₁ i).core x ∈ U) : i ∈ J :=
      ⟨_, Or.inr ((S.G₁ i).range_core_subset ⟨x,rfl⟩),hx⟩
    rcases a with ⟨i,x⟩|⟨i,x⟩ <;> rcases b with ⟨j,y⟩|⟨j,y⟩
    · change (S.F₁ i).core x = (S.F₁ j).core y at heq
      change (S.F₁ i).core x ∈ U at hU
      exact Set.mem_iUnion₂.mpr ⟨(i,j), ⟨hF i x hU,hF j y (heq ▸ hU)⟩,
        Or.inl (Or.inl ⟨(x,y),⟨fun hh => hne (congrArg Sum.inl hh),heq⟩,rfl⟩)⟩
    · change (S.F₁ i).core x = (S.G₁ j).core y at heq
      change (S.F₁ i).core x ∈ U at hU
      exact Set.mem_iUnion₂.mpr ⟨(i,j), ⟨hF i x hU,hG j y (heq ▸ hU)⟩,
        Or.inr ⟨(x,y),heq,rfl⟩⟩
    · change (S.G₁ i).core x = (S.F₁ j).core y at heq
      change (S.G₁ i).core x ∈ U at hU
      exact Set.mem_iUnion₂.mpr ⟨(j,i), ⟨hF j y (heq ▸ hU),hG i x hU⟩,
        Or.inr ⟨(y,x),heq.symm,heq.symm⟩⟩
    · change (S.G₁ i).core x = (S.G₁ j).core y at heq
      change (S.G₁ i).core x ∈ U at hU
      exact Set.mem_iUnion₂.mpr ⟨(i,j), ⟨hG i x hU,hG j y (heq ▸ hU)⟩,
        Or.inl (Or.inr ⟨(x,y),⟨fun hh => hne (congrArg Sum.inr hh),heq⟩,rfl⟩)⟩

/-- A locally finite family of compactly parametrized smooth curves can be
represented by finitely many smooth probe maps on any compact carrier.
The original parametrizations and compact domains are retained exactly. -/
theorem exists_stage3_finite_curve_probes {κ : Type} (A : κ → Set M)
    (hA : LocallyFinite A) (c : κ → Euc 1 → M) (T : κ → Set (Euc 1))
    (hc : ∀ k, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (c k))
    (hT : ∀ k, IsCompact (T k))
    (hsub : ∀ k, c k '' T k ⊆ A k)
    {U : Set M} (hU : IsCompact U) :
    ∃ (n : ℕ) (curve : Fin n → Euc 1 → M) (K_c : Fin n → Set (Euc 1)),
      (∀ j, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve j)) ∧
      (∀ j, IsCompact (K_c j)) ∧
      (∀ k t, t ∈ T k → c k t ∈ U →
        ∃ j, curve j = c k ∧ K_c j = T k) := by
  classical
  let J : Set κ := {k | (A k ∩ U).Nonempty}
  have hJ : J.Finite := hA.finite_nonempty_inter_compact hU
  letI : Finite J := hJ.to_subtype
  letI : Fintype J := Fintype.ofFinite J
  let n := Fintype.card J
  let e : Fin n ≃ J := (Fintype.equivFin _).symm
  let curve (j : Fin n) := c (e j).1
  let K_c (j : Fin n) := T (e j).1
  refine ⟨n,curve,K_c,fun j => hc _,fun j => hT _,fun k t ht hu => ?_⟩
  have hk : k ∈ J := ⟨c k t,hsub k ⟨t,ht,rfl⟩,hu⟩
  refine ⟨e.symm ⟨k,hk⟩,?_,?_⟩ <;> simp [curve,K_c]

end ActualSheets

section ActualMixedCurves
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S)

namespace Stage3MixedWhitneyArcs

def curveProbeDomain : Set (Euc 1) :=
  (fun s : ℝ => (WithLp.toLp 2 ![s] : Euc 1)) '' Set.Icc (-1) 1

private lemma curveProbeDomain_compact : IsCompact curveProbeDomain := by
  apply isCompact_Icc.image
  exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun j => by fin_cases j; exact continuous_id)

def curveProbeMap (k : D.κ) (b : Bool) (z : Euc 1) : M :=
  if b then D.sphereStripMap k (WithLp.toLp 2 ![(0:ℝ),z 0,0,0])
  else D.discStripMap k (WithLp.toLp 2 ![z 0,(0:ℝ),0,0])

private lemma curveProbeMap_smooth (k : D.κ) (b : Bool) :
    ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (D.curveProbeMap k b) := by
  cases b
  · change ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞
      (fun z : Euc 1 => D.discStripMap k (WithLp.toLp 2 ![z 0,(0:ℝ),0,0]))
    have h : ContDiff ℝ ∞ (fun z : Euc 1 => (WithLp.toLp 2 ![z 0,(0:ℝ),0,0] : Euc4)) := by
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j => ?_)
      fin_cases j
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_const
    exact (D.discStripMap_smooth k).comp h.contMDiff
  · change ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞
      (fun z : Euc 1 => D.sphereStripMap k (WithLp.toLp 2 ![(0:ℝ),z 0,0,0]))
    have h : ContDiff ℝ ∞ (fun z : Euc 1 => (WithLp.toLp 2 ![(0:ℝ),z 0,0,0] : Euc4)) := by
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j => ?_)
      fin_cases j
      · exact contDiff_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
      · exact contDiff_const
      · exact contDiff_const
    exact (D.sphereStripMap_smooth k).comp h.contMDiff

private lemma curveProbeMap_sub (k : D.κ) (b : Bool) :
    D.curveProbeMap k b '' curveProbeDomain ⊆ D.image k := by
  rintro x ⟨z,⟨s,hs,rfl⟩,rfl⟩
  cases b
  · change D.discStripMap k (WithLp.toLp 2 ![s,(0:ℝ),0,0]) ∈ D.image k
    exact Or.inl ⟨stripClock s hs,(D.discStripMap_on_arc k s hs).symm⟩
  · change D.sphereStripMap k (WithLp.toLp 2 ![(0:ℝ),s,0,0]) ∈ D.image k
    exact Or.inr ⟨stripClock s hs,(D.sphereStripMap_on_arc k s hs).symm⟩

/-- The actual selected Whitney-circle arcs are smooth probe curves,
with finite relevant indices on the chosen compact carrier. Avoidance
of this finite probe family on an inner Whitney disc rules out every
old guiding-arc intersection there. -/
theorem exists_finite_guide_arc_probes {U : Set M} (hU : IsCompact U) :
    ∃ (n : ℕ) (curve : Fin n → Euc 1 → M) (K_c : Fin n → Set (Euc 1)),
      (∀ j, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve j)) ∧
      (∀ j, IsCompact (K_c j)) ∧
      (∀ k (t : unitInterval), D.discArc k t ∈ U →
        ∃ j z, z ∈ K_c j ∧ curve j z = D.discArc k t) ∧
      (∀ k (t : unitInterval), D.sphereArc k t ∈ U →
        ∃ j z, z ∈ K_c j ∧ curve j z = D.sphereArc k t) := by
  have hlf : LocallyFinite (fun p : D.κ × Bool => D.image p.1) := by
    intro x
    obtain ⟨V,hV,hfin⟩ := D.locallyFinite_image x
    exact ⟨V,hV,(hfin.prod (Set.toFinite (Set.univ : Set Bool))).subset
      (fun p hp => ⟨hp,Set.mem_univ _⟩)⟩
  obtain ⟨n,curve,K_c,hsm,hcpt,hcov⟩ :=
    exists_stage3_finite_curve_probes (fun p : D.κ × Bool => D.image p.1) hlf
      (fun p => D.curveProbeMap p.1 p.2) (fun _ => curveProbeDomain)
      (fun p => D.curveProbeMap_smooth p.1 p.2) (fun _ => curveProbeDomain_compact)
      (fun p => D.curveProbeMap_sub p.1 p.2) hU
  refine ⟨n,curve,K_c,hsm,hcpt,?_,?_⟩
  · intro k t ht
    let s : ℝ := 2 * (t : ℝ) - 1
    have hs : s ∈ Set.Icc (-1:ℝ) 1 := by constructor <;> dsimp [s] <;> linarith [t.2.1,t.2.2]
    have he : stripClock s hs = t := by apply Subtype.ext; simp [stripClock,s]
    let z : Euc 1 := WithLp.toLp 2 ![s]
    have hz : z ∈ curveProbeDomain := ⟨s,hs,rfl⟩
    have hval : D.curveProbeMap k false z = D.discArc k t := by
      change D.discStripMap k (WithLp.toLp 2 ![s,(0:ℝ),0,0]) = _
      rw [D.discStripMap_on_arc k s hs,he]
    obtain ⟨j,hj,hKj⟩ := hcov (k,false) z hz (hval.symm ▸ ht)
    exact ⟨j,z,hKj.symm ▸ hz,by rw [hj]; exact hval⟩
  · intro k t ht
    let s : ℝ := 2 * (t : ℝ) - 1
    have hs : s ∈ Set.Icc (-1:ℝ) 1 := by constructor <;> dsimp [s] <;> linarith [t.2.1,t.2.2]
    have he : stripClock s hs = t := by apply Subtype.ext; simp [stripClock,s]
    let z : Euc 1 := WithLp.toLp 2 ![s]
    have hz : z ∈ curveProbeDomain := ⟨s,hs,rfl⟩
    have hval : D.curveProbeMap k true z = D.sphereArc k t := by
      change D.sphereStripMap k (WithLp.toLp 2 ![(0:ℝ),s,0,0]) = _
      rw [D.sphereStripMap_on_arc k s hs,he]
    obtain ⟨j,hj,hKj⟩ := hcov (k,true) z hz (hval.symm ▸ ht)
    exact ⟨j,z,hKj.symm ▸ hz,by rw [hj]; exact hval⟩
end Stage3MixedWhitneyArcs
end ActualMixedCurves


#print axioms stage3_exists_compact_probe_carrier
#print axioms exists_stage3_finite_surface_probes
#print axioms exists_stage3_finite_double_point_probes
#print axioms exists_stage3_finite_curve_probes
#print axioms Stage3MixedWhitneyArcs.exists_finite_guide_arc_probes
end Poincare4DModern.Core
