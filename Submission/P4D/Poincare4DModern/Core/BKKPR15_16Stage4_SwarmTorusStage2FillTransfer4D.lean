import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStage2Pairing4D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step34_CliffordDualsAndDET5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Controlled stability of Whitney-loop filling discs

The radial gluing proof is the one in the existing
BKKPR20_Step34_CliffordDualsAndDET5D module (where it is private).
This module applies the public controlled close-loop homotopy
theorem to a compact neighborhood of an original filling.
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

theorem swarm_glue_disc_and_boundary_homotopy
    {M : Type*} [TopologicalSpace M]
    (D_in : C(ClosedD2, M)) (γ : C(BoundaryS1, M))
    (H_hom : C(unitInterval × BoundaryS1, M))
    (hH0 : ∀ z : BoundaryS1, H_hom (0, z) = γ z)
    (hH1 : ∀ z : BoundaryS1, H_hom (1, z) = D_in (boundaryS1ToD2 z)) :
    ∃ D_out : C(ClosedD2, M),
      (∀ z : BoundaryS1, D_out (boundaryS1ToD2 z) = γ z) ∧
      (∀ w : ClosedD2, D_out w ∈ Set.range D_in ∨ D_out w ∈ Set.range H_hom) := by
  let z_ref : BoundaryS1 := ⟨EuclideanSpace.single 0 (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; simp⟩
  let A_in : Set ClosedD2 := {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 2}
  let A_out : Set ClosedD2 := {w : ClosedD2 | 1 / 2 ≤ ‖(w : Euc 2)‖}
  have hAin_cl : IsClosed A_in := isClosed_le continuous_subtype_val.norm continuous_const
  have hAout_cl : IsClosed A_out := isClosed_le continuous_const continuous_subtype_val.norm
  let doubleIn : ClosedD2 → ClosedD2 := fun w =>
    ⟨if h : ‖(w : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • (w : Euc 2) else 0, by
      by_cases h : ‖(w : Euc 2)‖ ≤ 1 / 2
      · rw [dite_eq_left h, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        linarith
      · rw [dite_eq_right h]; exact mem_closedBall_self zero_le_one⟩
  let uDir : ClosedD2 → BoundaryS1 := fun w =>
    ⟨if h : (w : Euc 2) = 0 then z_ref.1 else ‖(w : Euc 2)‖⁻¹ • (w : Euc 2), by
      by_cases h : (w : Euc 2) = 0
      · rw [dite_eq_left h]; exact z_ref.2
      · rw [dite_eq_right h, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (norm_pos_iff.mpr h), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
  let sRad : ClosedD2 → unitInterval := fun w =>
    ⟨max 0 (min 1 (2 - 2 * ‖(w : Euc 2)‖)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let Dfun : ClosedD2 → M := fun w =>
    if ‖(w : Euc 2)‖ ≤ 1 / 2 then D_in (doubleIn w) else H_hom (sRad w, uDir w)
  have h1_cont : ContinuousOn (fun w : ClosedD2 => D_in (doubleIn w)) A_in := by
    refine D_in.continuous.comp_continuousOn ?_
    rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
    exact (continuous_subtype_val.const_smul (2 : ℝ)).continuousOn.congr fun w hw => by
      have h1 : ‖(w : Euc 2)‖ ≤ 1 / 2 := hw
      change (if h : ‖(w : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • (w : Euc 2) else 0) = (2 : ℝ) • (w : Euc 2)
      rw [dite_eq_left h1]
  have h2_cont : ContinuousOn (fun w : ClosedD2 => H_hom (sRad w, uDir w)) A_out := by
    have hu_cont : ContinuousOn uDir A_out := by
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      have hne : ∀ w ∈ A_out, (w : Euc 2) ≠ 0 := fun w hw h0 => by
        have h1 : (1 / 2 : ℝ) ≤ ‖(w : Euc 2)‖ := hw; rw [h0, norm_zero] at h1; linarith
      exact ((continuous_subtype_val.norm.continuousOn.inv₀
        fun w hw => norm_ne_zero_iff.mpr (hne w hw)).smul continuous_subtype_val.continuousOn).congr
        fun w hw => by
          change (if h : (w : Euc 2) = 0 then z_ref.1 else ‖(w : Euc 2)‖⁻¹ • (w : Euc 2)) =
            ‖(w : Euc 2)‖⁻¹ • (w : Euc 2)
          rw [dite_eq_right (hne w hw)]
    have hs_cont : Continuous sRad :=
      Continuous.subtype_mk (continuous_const.max (continuous_const.min
        (continuous_const.sub (continuous_const.mul continuous_subtype_val.norm)))) _
    exact H_hom.continuous.comp_continuousOn (hs_cont.continuousOn.prodMk hu_cont)
  have hseam : ∀ w : ClosedD2, ‖(w : Euc 2)‖ = 1 / 2 → D_in (doubleIn w) = H_hom (sRad w, uDir w) := by
    intro w hw
    have hw_ne : (w : Euc 2) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw; norm_num at hw
    have hd_eq : doubleIn w = boundaryS1ToD2 (uDir w) := by
      ext1
      change (if h : ‖(w : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • (w : Euc 2) else 0) =
        (if h : (w : Euc 2) = 0 then z_ref.1 else ‖(w : Euc 2)‖⁻¹ • (w : Euc 2))
      rw [dite_eq_left hw.le, dite_eq_right hw_ne, hw]; norm_num
    have hs1 : sRad w = 1 := Subtype.ext (by change max 0 (min 1 (2 - 2 * ‖(w : Euc 2)‖)) = 1; rw [hw]; norm_num)
    rw [hd_eq, hs1, hH1 (uDir w)]
  have hDfun_cont : Continuous Dfun := by
    have hcov : A_in ∪ A_out = Set.univ := by
      ext w; simp only [A_in, A_out, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hAin_cl hAout_cl
    · exact h1_cont.congr fun w hw => by
        have h1 : ‖(w : Euc 2)‖ ≤ 1 / 2 := hw; dsimp only [Dfun]; rw [ite_eq_left h1]
    · exact h2_cont.congr fun w hw => by
        by_cases h1 : ‖(w : Euc 2)‖ ≤ 1 / 2
        · dsimp only [Dfun]; rw [ite_eq_left h1]; exact hseam w (le_antisymm h1 hw)
        · dsimp only [Dfun]; rw [ite_eq_right h1]
  refine ⟨⟨Dfun, hDfun_cont⟩, ?_, ?_⟩
  · intro z
    have hz1 : ‖(z : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 z
    have hz_ne : (z : Euc 2) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz1; exact zero_ne_one hz1
    have hnot : ¬ ‖(boundaryS1ToD2 z : Euc 2)‖ ≤ 1 / 2 := by change ¬ ‖(z : Euc 2)‖ ≤ 1 / 2; linarith
    change Dfun (boundaryS1ToD2 z) = γ z
    dsimp only [Dfun]; rw [ite_eq_right hnot]
    have hs0 : sRad (boundaryS1ToD2 z) = 0 :=
      Subtype.ext (by change max 0 (min 1 (2 - 2 * ‖(z : Euc 2)‖)) = 0; rw [hz1]; norm_num)
    have hu : uDir (boundaryS1ToD2 z) = z := by
      ext1
      change (if h : (z : Euc 2) = 0 then z_ref.1 else ‖(z : Euc 2)‖⁻¹ • (z : Euc 2)) = (z : Euc 2)
      rw [dite_eq_right hz_ne, hz1, inv_one, one_smul]
    rw [hs0, hu, hH0 z]
  · intro w
    change Dfun w ∈ Set.range D_in ∨ Dfun w ∈ Set.range H_hom
    dsimp only [Dfun]
    by_cases h1 : ‖(w : Euc 2)‖ ≤ 1 / 2
    · rw [ite_eq_left h1]; exact Or.inl ⟨doubleIn w, rfl⟩
    · rw [ite_eq_right h1]; exact Or.inr ⟨(sRad w, uDir w), rfl⟩


/-- A controlled filling in the complement of a closed obstacle persists
under all sufficiently small uniform perturbations of its boundary loop.
The original filling and the interpolating annulus are both contained in
the same controlled compact neighborhood. This is the topological
stability needed to transport Clause 6 fillings after a quantitative
nearby-pair correspondence has been produced. -/
theorem swarm_controlled_fill_stable_under_close_loops
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    {r : M → HalfLine} (hr : Continuous r)
    (hproper : Tendsto r (cocompact M) (cocompact HalfLine))
    {Z : Set M} (hZ : IsClosed Z) (η : ControlRadius)
    (γ : C(BoundaryS1,M)) (D : C(ClosedD2,M))
    (hD : ∀ z : BoundaryS1, D (boundaryS1ToD2 z) = γ z)
    (hclear : Disjoint (range D) Z)
    (hsmall : HasControlDiameter r (chainControlRadius η 3 (by omega)) (range D)) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ γ' : C(BoundaryS1,M), (∀ z, dist (γ' z) (γ z) < ε) →
        ∃ D' : C(ClosedD2,M), (∀ z, D' (boundaryS1ToD2 z) = γ' z) ∧
          Disjoint (range D') Z ∧ HasControlDiameter r η (range D') := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨N,_,hN,hNclear,_,_,hNsmall⟩ :=
    exists_disjoint_controlled_compact_nbhds hr hproper hZ
      (A := fun _ : Unit => range D) (fun _ => isCompact_range D.continuous)
      (fun _ => hclear) (fun a b hab => (hab (Subsingleton.elim a b)).elim)
      (locallyFinite_of_finite _) (fun _ => hsmall)
  have hγ : ∀ z, γ z ∈ interior (N ()) := fun z =>
    hN () ⟨boundaryS1ToD2 z,hD z⟩
  obtain ⟨ε,hε,hh⟩ := Poincare4DModern.Outer.exists_close_loop_homotopy_manifold hr (δ := η)
    isOpen_interior γ hγ
  refine ⟨ε,hε,?_⟩
  intro γ' hClose
  obtain ⟨H,hH0,hH1,hHO,_⟩ := hh γ' hClose
  let rev (s : unitInterval) : unitInterval := ⟨1-s.1,by
    constructor <;> linarith [s.2.1,s.2.2]⟩
  have hrev : Continuous rev := (continuous_const.sub continuous_subtype_val).subtype_mk _
  let H' : C(unitInterval × BoundaryS1,M) :=
    ⟨fun p => H (rev p.1,p.2),H.continuous.comp ((hrev.comp continuous_fst).prodMk continuous_snd)⟩
  have h0 (z : BoundaryS1) : H' (0,z) = γ' z := by
    change H (rev 0,z) = γ' z
    rw [show rev 0 = 1 from Subtype.ext (by norm_num [rev]),hH1]
  have h1 (z : BoundaryS1) : H' (1,z) = D (boundaryS1ToD2 z) := by
    change H (rev 1,z) = _
    rw [show rev 1 = 0 from Subtype.ext (by norm_num [rev]),hH0,hD]
  obtain ⟨D',hD',hsub⟩ := swarm_glue_disc_and_boundary_homotopy D γ' H' h0 h1
  have hDsub : range D' ⊆ N () := by
    rintro _ ⟨w,rfl⟩
    rcases hsub w with h | ⟨p,hp⟩
    · exact interior_subset (hN () h)
    · rw [← hp]
      exact interior_subset (hHO (rev p.1) p.2)
  exact ⟨D',hD',(hNclear ()).mono_left hDsub,(hNsmall ()).mono hDsub⟩

section OffsetLoops

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K₁ K₂ : Set M}
  {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}

/-- The true continuous core of a constant normal slice. -/
def swarmDiscSlice {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (v : ClosedD2) : C(ClosedD2,M) :=
  ⟨fun x => D.framing (x,v), D.framing.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- Uniform continuity on the compact endpoint-and-normal parameter
domain controls every point of the affine segment simultaneously. -/
theorem swarm_segment_slice_uniform
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    {e : ℝ} (he : 0 < e) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ (x₁ x₂ y₁ y₂ : ClosedD2) (v : ClosedD2) (t : unitInterval),
        dist y₁ x₁ < τ → dist y₂ x₂ < τ → ‖(v : Euc2)‖ < τ →
        dist (swarmDiscSlice D v (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2))
          (D.core (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2)) < e := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let F : (ClosedD2 × ClosedD2) × ClosedD2 × unitInterval → M := fun p =>
    D.framing (closedD2Seg p.1.1 p.1.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2,p.2.1)
  have hcont : Continuous F := by
    apply D.framing.continuous.comp
    refine (Continuous.subtype_mk ?_ _).prodMk (continuous_fst.comp continuous_snd)
    exact ((continuous_const.sub (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).add
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).smul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
  obtain ⟨τ,hτ,huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hcont) e he
  refine ⟨τ,hτ,?_⟩
  intro x₁ x₂ y₁ y₂ v t hy₁ hy₂ hv
  let o : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  have hdist : dist ((y₁,y₂),v,t) ((x₁,x₂),o,t) < τ := by
    simp only [Prod.dist_eq,max_lt_iff,dist_self]
    exact ⟨⟨hy₁,hy₂⟩,⟨by simpa [Subtype.dist_eq,o] using hv,hτ⟩⟩
  exact huc hdist

/-- The canonical segment Whitney loop of two nearby normal slices is
uniformly close to the original segment loop when both ordered pairs of
preimages are sufficiently close. The identification is pointwise with
the literal whitneySegLoop, including its endpoints. -/
theorem swarm_whitneySegLoop_slice_uniform
    (D : CInfFramedDisc b₁) (E : CInfFramedDisc b₂)
    {e : ℝ} (he : 0 < e) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ (p q p' q' : ClosedD2 × ClosedD2) (v w : ClosedD2)
        (hp : D.core p.1 = E.core p.2) (hq : D.core q.1 = E.core q.2)
        (hp' : swarmDiscSlice D v p'.1 = swarmDiscSlice E w p'.2)
        (hq' : swarmDiscSlice D v q'.1 = swarmDiscSlice E w q'.2),
        dist p' p < τ → dist q' q < τ → ‖(v : Euc2)‖ < τ → ‖(w : Euc2)‖ < τ →
        ∀ z : BoundaryS1, dist
          (whitneySegLoop (swarmDiscSlice D v) (swarmDiscSlice E w)
            p'.1 q'.1 p'.2 q'.2 hp' hq' z)
          (whitneySegLoop D.core E.core p.1 q.1 p.2 q.2 hp hq z) < e := by
  obtain ⟨a,ha,hD⟩ := swarm_segment_slice_uniform D he
  obtain ⟨b,hb,hE⟩ := swarm_segment_slice_uniform E he
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro p q p' q' v w hp hq hp' hq' hd₁ hd₂ hv hw z
  have hd₁' := max_lt_iff.mp (by simpa [Prod.dist_eq] using hd₁ :
    max (dist p'.1 p.1) (dist p'.2 p.2) < min a b)
  have hd₂' := max_lt_iff.mp (by simpa [Prod.dist_eq] using hd₂ :
    max (dist q'.1 q.1) (dist q'.2 q.2) < min a b)
  have h0 : |(z : Euc2) 0| ≤ 1 := by
    simpa [Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp z.2] using PiLp.norm_apply_le (z : Euc2) (0 : Fin 2)
  let t : unitInterval := ⟨(1-(z : Euc2) 0)/2,by
    constructor <;> linarith [(abs_le.mp h0).1,(abs_le.mp h0).2]⟩
  by_cases hz : (0:ℝ) ≤ (z : Euc2) 1
  · simp only [whitneySegLoop,ContinuousMap.coe_mk,ite_eq_left hz]
    exact hD p.1 q.1 p'.1 q'.1 v t
      (hd₁'.1.trans_le (min_le_left _ _)) (hd₂'.1.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _))
  · simp only [whitneySegLoop,ContinuousMap.coe_mk,ite_eq_right hz]
    exact hE p.2 q.2 p'.2 q'.2 w t
      (hd₁'.2.trans_le (min_le_right _ _)) (hd₂'.2.trans_le (min_le_right _ _)) (hw.trans_le (min_le_right _ _))

/-- Finite algebraic pairing together with actual controlled fillings of
the canonical straight-segment Whitney loops. -/
structure SwarmFilledPairing
    (r : M → HalfLine) (η : ControlRadius) (Z : Set M)
    (f g : C(ClosedD2,M)) (S : Set (ClosedD2 × ClosedD2))
    (sgn : ClosedD2 × ClosedD2 → ℤ)
    extends SwarmFiniteOppositePairing S sgn where
  hit : ∀ p : S, f p.1.1 = g p.1.2
  fill : ∀ p : S, ∃ D : C(ClosedD2,M),
    (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
      whitneySegLoop f g p.1.1 (inv p).1.1 p.1.2 (inv p).1.2
        (hit p) (hit (inv p)) z) ∧
    Disjoint (range D) Z ∧ HasControlDiameter r η (range D)

/-- A quantitatively close sign-preserving coincidence correspondence
transports the *continuous Whitney-loop filling discs* as well as the
finite algebraic pairing. Compactness is applied per original finite
coincidence set, so all its paired loops work for the same offset
threshold. -/
theorem swarm_offset_filled_pairing_of_close_correspondence
    (D : CInfFramedDisc b₁) (E : CInfFramedDisc b₂)
    {r : M → HalfLine} (hr : Continuous r)
    (hproper : Tendsto r (cocompact M) (cocompact HalfLine))
    {Z : Set M} (hZ : IsClosed Z) (η : ControlRadius)
    {S : Set (ClosedD2 × ClosedD2)} {sgn : ClosedD2 × ClosedD2 → ℤ}
    (A : SwarmFilledPairing r (chainControlRadius η 3 (by omega)) Z D.core E.core S sgn)
    (S' : ClosedD2 → ClosedD2 → Set (ClosedD2 × ClosedD2))
    (sgn' : ClosedD2 → ClosedD2 → ClosedD2 × ClosedD2 → ℤ)
    (hHit : ∀ v w (p : S' v w), swarmDiscSlice D v p.1.1 = swarmDiscSlice E w p.1.2)
    (hCorr : ∀ τ : ℝ, 0 < τ → ∃ ε : ℝ, 0 < ε ∧
      ∀ v w : ClosedD2, ‖(v : Euc2)‖ < ε → ‖(w : Euc2)‖ < ε →
        ∃ e : S ≃ S' v w, (∀ p, sgn' v w (e p).1 = sgn p.1) ∧
          ∀ p, dist (e p).1 p.1 < τ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v w : ClosedD2, ‖(v : Euc2)‖ < ε → ‖(w : Euc2)‖ < ε →
      Nonempty (SwarmFilledPairing r η Z (swarmDiscSlice D v) (swarmDiscSlice E w)
        (S' v w) (sgn' v w)) := by
  classical
  let γ (p : S) := whitneySegLoop D.core E.core p.1.1 (A.inv p).1.1
    p.1.2 (A.inv p).1.2 (A.hit p) (A.hit (A.inv p))
  choose F hF hc hsm using A.fill
  choose a ha hfill using fun p : S =>
    swarm_controlled_fill_stable_under_close_loops hr hproper hZ η (γ p) (F p) (hF p) (hc p) (hsm p)
  choose b hb hloop using fun p : S => swarm_whitneySegLoop_slice_uniform D E (ha p)
  let : Fintype S := A.finite.fintype
  let R : Finset ℝ := insert 1 (Finset.univ.image b)
  have hR : R.Nonempty := Finset.insert_nonempty _ _
  let τ := R.min' hR
  have hτ : 0 < τ := by
    rw [show τ = R.min' hR from rfl,Finset.lt_min'_iff]
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · norm_num
    · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hz
      exact hb p
  have hτb (p : S) : τ ≤ b p :=
    Finset.min'_le R _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩))
  obtain ⟨ε,hε,hcorr⟩ := hCorr τ hτ
  refine ⟨min ε τ,lt_min hε hτ,?_⟩
  intro v w hv hw
  obtain ⟨e,he,hnear⟩ := hcorr v w (hv.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _))
  let B := A.toSwarmFiniteOppositePairing.transport e he
  refine ⟨{ toSwarmFiniteOppositePairing := B, hit := hHit v w, fill := ?_ }⟩
  intro y
  let p := e.symm y
  have hy : e p = y := e.apply_symm_apply y
  have hpair : e (A.inv p) = B.inv y := rfl
  let γ' := whitneySegLoop (swarmDiscSlice D v) (swarmDiscSlice E w)
    (e p).1.1 (e (A.inv p)).1.1 (e p).1.2 (e (A.inv p)).1.2
    (hHit v w (e p)) (hHit v w (e (A.inv p)))
  have hclose : ∀ z, dist (γ' z) (γ p z) < a p :=
    hloop p p.1 (A.inv p).1 (e p).1 (e (A.inv p)).1 v w
      (A.hit p) (A.hit (A.inv p)) (hHit v w (e p)) (hHit v w (e (A.inv p)))
      ((hnear p).trans_le (hτb p)) ((hnear (A.inv p)).trans_le (hτb p))
      (hv.trans_le ((min_le_right _ _).trans (hτb p)))
      (hw.trans_le ((min_le_right _ _).trans (hτb p)))
  obtain ⟨H,hH,hHclear,hHsmall⟩ := hfill p γ' hclose
  refine ⟨H,?_,hHclear,hHsmall⟩
  intro z
  rw [hH]
  unfold γ'
  simp only [hy,hpair]

end OffsetLoops

/-- Convexity keeps all straight-segment parameters of central
intersection pairs inside the closed central half-disc. -/
theorem swarm_closedD2Seg_central {x y : ClosedD2}
    (hx : ‖(x : Euc2)‖ ≤ 1/2) (hy : ‖(y : Euc2)‖ ≤ 1/2)
    (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ‖(closedD2Seg x y t h0 h1 : Euc2)‖ ≤ 1/2 := by
  change ‖(1-t) • (x : Euc2) + t • (y : Euc2)‖ ≤ 1/2
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr h1),Real.norm_of_nonneg h0]
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hx),mul_nonneg h0 (sub_nonneg.mpr hy)]

/-- Exact equality of paired segment loops when the two pairs of maps
agree on the central half-disc. No perturbation of their loop boundary
parametrizations is needed. -/
theorem swarm_whitneySegLoop_eq_of_central
    {M : Type} [TopologicalSpace M] {f g f' g' : C(ClosedD2,M)}
    (hf : ∀ x : ClosedD2, ‖(x : Euc2)‖ ≤ 1/2 → f x = f' x)
    (hg : ∀ x : ClosedD2, ‖(x : Euc2)‖ ≤ 1/2 → g x = g' x)
    {x₁ x₂ y₁ y₂ : ClosedD2}
    (hx₁ : ‖(x₁ : Euc2)‖ ≤ 1/2) (hx₂ : ‖(x₂ : Euc2)‖ ≤ 1/2)
    (hy₁ : ‖(y₁ : Euc2)‖ ≤ 1/2) (hy₂ : ‖(y₂ : Euc2)‖ ≤ 1/2)
    (h₁ : f x₁ = g y₁) (h₂ : f x₂ = g y₂)
    (h₁' : f' x₁ = g' y₁) (h₂' : f' x₂ = g' y₂) :
    whitneySegLoop f g x₁ x₂ y₁ y₂ h₁ h₂ =
      whitneySegLoop f' g' x₁ x₂ y₁ y₂ h₁' h₂' := by
  ext z
  by_cases hz : (0:ℝ) ≤ (z : Euc2) 1
  · simp only [whitneySegLoop,ContinuousMap.coe_mk,ite_eq_left hz]
    exact hf _ (swarm_closedD2Seg_central hx₁ hx₂ _ _ _)
  · simp only [whitneySegLoop,ContinuousMap.coe_mk,ite_eq_right hz]
    exact hg _ (swarm_closedD2Seg_central hy₁ hy₂ _ _ _)

section V4

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  (Qv : P1APreparedStage3Output_v4 η P)

private theorem swarmOffset_hit (i j : SwarmV4CapLabel Qv) (v w : ClosedD2)
    (p : swarmV4OffsetPairs Qv i j v.1 w.1) :
    swarmDiscSlice (Qv.capSmooth i.1 i.2).disc v p.1.1 =
      swarmDiscSlice (Qv.capSmooth j.1 j.2).disc w p.1.2 := by
  change (Qv.capSmooth i.1 i.2).disc.framing (p.1.1,v) =
    (Qv.capSmooth j.1 j.2).disc.framing (p.1.2,w)
  rw [← (Qv.capSmooth i.1 i.2).disc.extMap_eq,← (Qv.capSmooth j.1 j.2).disc.extMap_eq]
  exact p.2.2

/-- Transfer the genuine Clause 6 opposite-sign pairing AND its
controlled body-complement filling discs to all sufficiently small
independent normal slices of any pair of prepared caps. This includes
the self case, and two distinct slices of the same original cap. -/
theorem swarm_v4_pair_offset_filled
    (η' : ControlRadius) (hη : ∀ t, η t ≤ chainControlRadius η' 3 (by omega) t)
    (i j : SwarmV4CapLabel Qv) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v w : ClosedD2, ‖(v : Euc2)‖ < ε → ‖(w : Euc2)‖ < ε →
      Nonempty (SwarmFilledPairing r η' Qv.Q.bodyObstacle_v4
        (swarmDiscSlice (Qv.capSmooth i.1 i.2).disc v)
        (swarmDiscSlice (Qv.capSmooth j.1 j.2).disc w)
        (swarmV4OffsetPairs Qv i j v.1 w.1) (swarmV4OffsetSign Qv i j v.1 w.1)) := by
  classical
  by_cases h : i = j
  · subst j
    let D := (Qv.capSmooth i.1 i.2).disc
    let S := {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}
    obtain ⟨T,hsign,hfill⟩ := Qv.caps_self_trivial_signed i.1 i.2
    have hS : T.points = S := by
      rw [T.eq_offdiag_coincidence,← Qv.swarm_preparedCapCore_eq]
    let sig (p : ClosedD2 × ClosedD2) := manifoldTransverseSign4D P.orient
      (discCoreMap4D D) (discCoreMap4D D) p.1.1 p.2.1
    let TT : SwarmFilledPairing r (chainControlRadius η' 3 (by omega))
        Qv.Q.bodyObstacle_v4 D.core D.core T.points sig := {
      finite := T.finite
      inv := T.pairInvolution
      involutive := T.involutive
      no_fixed := T.no_fixed
      opposite := fun p => by
        rw [show sig (T.pairInvolution p).1 = _ from (hsign _).symm,
          show sig p.1 = _ from (hsign p).symm,T.opposite_sign]
        cases T.sign p <;> decide
      sign_abs := fun p => by
        rw [show sig p.1 = _ from (hsign p).symm]
        cases T.sign p <;> decide
      hit := fun p => (Set.ext_iff.mp hS _ |>.mp p.2).2
      fill := fun p => by
        obtain ⟨F,hF,hclear,hsmall⟩ := hfill p
        refine ⟨F,?_,hclear,hasControlDiameter_mono_radius hη hsmall⟩
        simpa only [← Qv.swarm_preparedCapCore_eq i.1 i.2] using hF }
    let AS : SwarmFilledPairing r (chainControlRadius η' 3 (by omega))
        Qv.Q.bodyObstacle_v4 D.core D.core S sig := hS ▸ TT
    have hne (x y : ClosedD2) (hne : x ≠ y) :
        (⟨i.1,(i.2,x)⟩ : Σ k : Qv.Q.S.κ, PreparedCapIndex (Qv.Q.transverseSurface k) × ClosedD2) ≠
          ⟨i.1,(i.2,y)⟩ := by
      intro hh
      exact hne (congrArg Prod.snd (Sigma.mk.inj_iff.mp hh).2.eq)
    apply swarm_offset_filled_pairing_of_close_correspondence D D P.continuous_r P.proper_r
      Qv.swarm_bodyObstacle_v4_closed η' AS
      (fun v w => swarmV4OffsetPairs Qv i i v.1 w.1)
      (fun v w => swarmV4OffsetSign Qv i i v.1 w.1) (swarmOffset_hit Qv i i)
    intro τ hτ
    obtain ⟨ε,hε,_,heq⟩ := swarm_self_disc_parallelOffset_signs_close P.orient τ hτ D
      (fun x y hxy he => by
        obtain ⟨h1,h2⟩ := Qv.cap_inter_central i.1 i.1 i.2 i.2 x y (hne x y hxy) he
        exact ⟨h1.trans (by norm_num),h2.trans (by norm_num)⟩)
      (fun x y hxy he =>
        (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          ((D.extMap_eq (x,⟨0,mem_closedBall_self zero_le_one⟩)).trans
            (he.trans (D.extMap_eq (y,⟨0,mem_closedBall_self zero_le_one⟩)).symm))).mpr
          (Qv.cap_transverse i.1 i.1 i.2 i.2 x y (hne x y hxy))) AS.finite
    refine ⟨ε,hε,?_⟩
    intro v w hv hw
    obtain ⟨e,he,hn⟩ := heq v.1 w.1 hv hw
    let R' := {p : ClosedD2 × ClosedD2 | (p.1 ≠ p.2 ∨ v.1 ≠ w.1) ∧
      discOffsetCore4D D v.1 p.1.1 = discOffsetCore4D D w.1 p.2.1}
    have hs : R' = swarmV4OffsetPairs Qv i i v.1 w.1 := by
      ext p
      simp [R',swarmV4OffsetPairs,D]
      tauto
    let e' : R' ≃ swarmV4OffsetPairs Qv i i v.1 w.1 := {
      toFun := fun p => ⟨p.1,hs ▸ p.2⟩
      invFun := fun p => ⟨p.1,hs.symm ▸ p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    exact ⟨e.trans e',he,hn⟩
  · let D := (Qv.capSmooth i.1 i.2).disc
    let E := (Qv.capSmooth j.1 j.2).disc
    let S := {p : ClosedD2 × ClosedD2 | D.core p.1 = E.core p.2}
    obtain ⟨T,hsign,hfill⟩ := Qv.caps_alg_trivial_distinct_signed i.1 j.1 i.2 j.2 h
    have hS : T.points = S := by
      rw [T.eq_coincidence,← Qv.swarm_preparedCapCore_eq,← Qv.swarm_preparedCapCore_eq]
    let sig (p : ClosedD2 × ClosedD2) := manifoldTransverseSign4D P.orient
      (discCoreMap4D D) (discCoreMap4D E) p.1.1 p.2.1
    let TT : SwarmFilledPairing r (chainControlRadius η' 3 (by omega))
        Qv.Q.bodyObstacle_v4 D.core E.core T.points sig := {
      finite := T.finite
      inv := T.pairInvolution
      involutive := T.involutive
      no_fixed := T.no_fixed
      opposite := fun p => by
        rw [show sig (T.pairInvolution p).1 = _ from (hsign _).symm,
          show sig p.1 = _ from (hsign p).symm,T.opposite_sign]
        cases T.sign p <;> decide
      sign_abs := fun p => by
        rw [show sig p.1 = _ from (hsign p).symm]
        cases T.sign p <;> decide
      hit := fun p => Set.ext_iff.mp hS _ |>.mp p.2
      fill := fun p => by
        obtain ⟨F,hF,hclear,hsmall⟩ := hfill p
        refine ⟨F,?_,hclear,hasControlDiameter_mono_radius hη hsmall⟩
        simpa only [← Qv.swarm_preparedCapCore_eq i.1 i.2,← Qv.swarm_preparedCapCore_eq j.1 j.2] using hF }
    let AS : SwarmFilledPairing r (chainControlRadius η' 3 (by omega))
        Qv.Q.bodyObstacle_v4 D.core E.core S sig := hS ▸ TT
    have hne (x y : ClosedD2) :
        (⟨i.1,(i.2,x)⟩ : Σ k : Qv.Q.S.κ, PreparedCapIndex (Qv.Q.transverseSurface k) × ClosedD2) ≠
          ⟨j.1,(j.2,y)⟩ := by
      intro hh
      exact h (congrArg (fun z : Σ k : Qv.Q.S.κ, PreparedCapIndex (Qv.Q.transverseSurface k) × ClosedD2 =>
        (⟨z.1,z.2.1⟩ : SwarmV4CapLabel Qv)) hh)
    apply swarm_offset_filled_pairing_of_close_correspondence D E P.continuous_r P.proper_r
      Qv.swarm_bodyObstacle_v4_closed η' AS
      (fun v w => swarmV4OffsetPairs Qv i j v.1 w.1)
      (fun v w => swarmV4OffsetSign Qv i j v.1 w.1) (swarmOffset_hit Qv i j)
    intro τ hτ
    obtain ⟨ε,hε,_,heq⟩ := swarm_distinct_disc_parallelOffset_signs_close P.orient τ hτ D E
      (fun x y he => by
        obtain ⟨h1,h2⟩ := Qv.cap_inter_central i.1 j.1 i.2 j.2 x y (hne x y) he
        exact ⟨h1.trans (by norm_num),h2.trans (by norm_num)⟩)
      (fun x y he =>
        (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          ((D.extMap_eq (x,⟨0,mem_closedBall_self zero_le_one⟩)).trans
            (he.trans (E.extMap_eq (y,⟨0,mem_closedBall_self zero_le_one⟩)).symm))).mpr
          (Qv.cap_transverse i.1 j.1 i.2 j.2 x y (hne x y))) AS.finite
    refine ⟨ε,hε,?_⟩
    intro v w hv hw
    obtain ⟨e,he,hn⟩ := heq v.1 w.1 hv hw
    let R' := {p : ClosedD2 × ClosedD2 | discOffsetCore4D D v.1 p.1.1 =
      discOffsetCore4D E w.1 p.2.1}
    have hs : R' = swarmV4OffsetPairs Qv i j v.1 w.1 := by
      ext p; simp [R',swarmV4OffsetPairs,D,E,h]
    let e' : R' ≃ swarmV4OffsetPairs Qv i j v.1 w.1 := {
      toFun := fun p => ⟨p.1,hs ▸ p.2⟩
      invFun := fun p => ⟨p.1,hs.symm ▸ p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    exact ⟨e.trans e',he,hn⟩

/-- Every pair of cap slices has controlled filling data at once,
using positive per-original-cap bounds, even if the family is infinite. -/
theorem swarm_v4_simultaneous_offset_filled
    (η' : ControlRadius) (hη : ∀ t, η t ≤ chainControlRadius η' 3 (by omega) t) :
    ∃ ε : SwarmV4CapLabel Qv → ℝ, (∀ i, 0 < ε i ∧ ε i ≤ 1/4) ∧
      ∀ (i j : SwarmV4CapLabel Qv) (v w : ClosedD2),
        ‖(v : Euc2)‖ < ε i → ‖(w : Euc2)‖ < ε j →
        Nonempty (SwarmFilledPairing r η' Qv.Q.bodyObstacle_v4
          (swarmDiscSlice (Qv.capSmooth i.1 i.2).disc v)
          (swarmDiscSlice (Qv.capSmooth j.1 j.2).disc w)
          (swarmV4OffsetPairs Qv i j v.1 w.1) (swarmV4OffsetSign Qv i j v.1 w.1)) := by
  classical
  choose d hd hpair using swarm_v4_pair_offset_filled Qv η' hη
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨a,ha,hbound⟩ := swarm_locallyFinite_pair_thresholds
    (swarm_v4_cap_framings_lf Qv) (fun i => isCompact_range (swarmV4CapMap Qv i).continuous) d hd
  let ε (i : SwarmV4CapLabel Qv) := min (a i) (1/4)
  refine ⟨ε,fun i => ⟨lt_min (ha i) (by norm_num),min_le_right _ _⟩,?_⟩
  intro i j v w hv hw
  by_cases h : (range (swarmV4CapMap Qv i) ∩ range (swarmV4CapMap Qv j)).Nonempty
  · obtain ⟨h1,h2⟩ := hbound i j h
    exact hpair i j v w
      (hv.trans_le ((min_le_left _ _).trans h1)) (hw.trans_le ((min_le_left _ _).trans h2))
  · let S := swarmV4OffsetPairs Qv i j v.1 w.1
    have hS : IsEmpty S := ⟨fun p => by
      apply h
      exact ⟨_,⟨(p.1.1,v),rfl⟩,⟨(p.1.2,w),(swarmOffset_hit Qv i j v w p).symm⟩⟩⟩
    exact ⟨{
      finite := Set.finite_empty.subset (fun p hp => (hS.false ⟨p,hp⟩).elim)
      inv := id
      involutive := fun _ => rfl
      no_fixed := fun p => (hS.false p).elim
      opposite := fun p => (hS.false p).elim
      sign_abs := fun p => (hS.false p).elim
      hit := fun p => (hS.false p).elim
      fill := fun p => (hS.false p).elim }⟩

/-- The actual parallel subcaps inherit the filled signed pairing, not just
the algebraic pairing. All paired Whitney segments are central, so their
actual base reparametrization leaves the entire loop exactly unchanged. -/
theorem swarm_v4_simultaneous_parallel_subcap_filled
    (η' : ControlRadius) (hη : ∀ t, η t ≤ chainControlRadius η' 3 (by omega) t) :
    ∃ ε : SwarmV4CapLabel Qv → ℝ,
      (∀ i, 0 < ε i ∧ ε i ≤ 1/4) ∧
      ∀ (i j : SwarmV4CapLabel Qv) (s₁ s₂ : Bool)
        {o₁ o₂ ρ₁ ρ₂ : ℝ} (ho₁ : |o₁| ≤ 1/2) (ho₂ : |o₂| ≤ 1/2)
        (hρ₁0 : 0 < ρ₁) (hρ₂0 : 0 < ρ₂) (hρ₁ : ρ₁ ≤ 1/32) (hρ₂ : ρ₂ ≤ 1/32),
        |o₁| < ε i → |o₂| < ε j →
        let D := ((Qv.capSmooth i.1 i.2).swarmParSubCap s₁ ho₁ hρ₁0 hρ₁).disc
        let E := ((Qv.capSmooth j.1 j.2).swarmParSubCap s₂ ho₂ hρ₂0 hρ₂).disc
        Nonempty (SwarmFilledPairing r η' Qv.Q.bodyObstacle_v4 D.core E.core
          {p : ClosedD2 × ClosedD2 | (i,p.1,o₁) ≠ (j,p.2,o₂) ∧ D.core p.1 = E.core p.2}
          (fun p => manifoldTransverseSign4D P.orient (discCoreMap4D D) (discCoreMap4D E)
            p.1.1 p.2.1)) := by
  classical
  obtain ⟨a,ha,hpairs⟩ := swarm_v4_simultaneous_offset_filled Qv η' hη
  obtain ⟨b,hb,hclear⟩ := swarm_v4_simultaneous_cap_offset_clearance Qv
  let ε (i : SwarmV4CapLabel Qv) := min (a i) (b i)
  refine ⟨ε,fun i => ⟨lt_min (ha i).1 (hb i),(min_le_left _ _).trans (ha i).2⟩,?_⟩
  intro i j s₁ s₂ o₁ o₂ ρ₁ ρ₂ ho₁ ho₂ hρ₁0 hρ₂0 hρ₁ hρ₂ h₁ h₂ D E
  let v := swarmCapOffset o₁
  let w := swarmCapOffset o₂
  have hv : ‖v‖ < a i := by
    rw [swarmCapOffset_norm]
    exact h₁.trans_le (min_le_left _ _)
  have hw : ‖w‖ < a j := by
    rw [swarmCapOffset_norm]
    exact h₂.trans_le (min_le_left _ _)
  let vv : ClosedD2 := ⟨v,mem_closedBall_zero_iff.mpr
    ((hv.le.trans (ha i).2).trans (by norm_num))⟩
  let ww : ClosedD2 := ⟨w,mem_closedBall_zero_iff.mpr
    ((hw.le.trans (ha j).2).trans (by norm_num))⟩
  obtain ⟨A⟩ := hpairs i j vv ww hv hw
  have hneq (x y : ClosedD2) : (i,x,o₁) ≠ (j,y,o₂) ↔ (i,x,v) ≠ (j,y,w) := by
    simp only [Prod.mk.injEq,ne_eq]
    exact not_congr (and_congr_right' (and_congr_right' swarmCapOffset_injective.eq_iff.symm))
  have hraw (x y : ClosedD2) (hne : (i,x,v) ≠ (j,y,w))
      (heq : discOffsetCore4D (Qv.capSmooth i.1 i.2).disc v x.1 =
        discOffsetCore4D (Qv.capSmooth j.1 j.2).disc w y.1) :
      ‖(x : Euc2)‖ < 1/2 ∧ ‖(y : Euc2)‖ < 1/2 := by
    have hn : (i,(x,vv)) ≠ (j,(y,ww)) := by
      intro h
      exact hne (congrArg (fun p : SwarmV4CapLabel Qv × StandardHandle => (p.1,p.2.1,p.2.2.1)) h)
    have hv' : ‖(vv : Euc2)‖ < b i := by
      show ‖v‖ < b i
      rw [swarmCapOffset_norm]
      exact h₁.trans_le (min_le_right _ _)
    have hw' : ‖(ww : Euc2)‖ < b j := by
      show ‖w‖ < b j
      rw [swarmCapOffset_norm]
      exact h₂.trans_le (min_le_right _ _)
    have hh : swarmV4CapMap Qv i (x,vv) = swarmV4CapMap Qv j (y,ww) := by
      change (Qv.capSmooth i.1 i.2).disc.framing (x,vv) =
        (Qv.capSmooth j.1 j.2).disc.framing (y,ww)
      rw [← (Qv.capSmooth i.1 i.2).disc.extMap_eq,← (Qv.capSmooth j.1 j.2).disc.extMap_eq]
      exact heq
    exact ⟨(hclear i j (x,vv) (y,ww) hn hv' hw' hh).1,
      (hclear i j (x,vv) (y,ww) hn hv' hw' hh).2.1⟩
  let φ (x : ClosedD2) : ClosedD2 :=
    ⟨swarmPuncDiskDiffeo2D.toEquiv x.1,mem_closedBall_zero_iff.mpr
      (by rw [norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp x.2)⟩
  have hφ_inj : Function.Injective φ := fun x y h =>
    Subtype.ext (swarmPuncDiskDiffeo2D.toEquiv.injective (congrArg Subtype.val h))
  have hD (x : ClosedD2) : D.core x =
      discOffsetCore4D (Qv.capSmooth i.1 i.2).disc v (φ x).1 := by
    change D.framing (x,⟨0,mem_closedBall_self zero_le_one⟩) = _
    rw [← D.extMap_eq]
    exact (Qv.capSmooth i.1 i.2).swarm_parallel_coreMap_eq s₁ ho₁ hρ₁0 hρ₁ x.1
  have hE (y : ClosedD2) : E.core y =
      discOffsetCore4D (Qv.capSmooth j.1 j.2).disc w (φ y).1 := by
    change E.framing (y,⟨0,mem_closedBall_self zero_le_one⟩) = _
    rw [← E.extMap_eq]
    exact (Qv.capSmooth j.1 j.2).swarm_parallel_coreMap_eq s₂ ho₂ hρ₂0 hρ₂ y.1
  let S := {p : ClosedD2 × ClosedD2 | (i,p.1,o₁) ≠ (j,p.2,o₂) ∧ D.core p.1 = E.core p.2}
  have hset : swarmV4OffsetPairs Qv i j v w = S := by
    ext p
    constructor
    · intro hp
      obtain ⟨hx,hy⟩ := hraw p.1 p.2 hp.1 hp.2
      have hxφ : φ p.1 = p.1 := Subtype.ext (swarmPuncDiskDiffeo2D_eq_id_of_norm_le hx.le)
      have hyφ : φ p.2 = p.2 := Subtype.ext (swarmPuncDiskDiffeo2D_eq_id_of_norm_le hy.le)
      exact ⟨(hneq _ _).mpr hp.1,by rw [hD,hE,hxφ,hyφ]; exact hp.2⟩
    · intro hp
      have hn : (i,φ p.1,v) ≠ (j,φ p.2,w) := by
        intro h
        apply (hneq _ _).mp hp.1
        have h1 : i = j := congrArg Prod.fst h
        have h2 : φ p.1 = φ p.2 := congrArg (fun z : SwarmV4CapLabel Qv × ClosedD2 × Euc2 => z.2.1) h
        have h3 : v = w := congrArg (fun z : SwarmV4CapLabel Qv × ClosedD2 × Euc2 => z.2.2) h
        exact Prod.ext h1 (Prod.ext (hφ_inj h2) h3)
      have he := hp.2
      rw [hD,hE] at he
      obtain ⟨hx,hy⟩ := hraw (φ p.1) (φ p.2) hn he
      change ‖swarmPuncDiskDiffeo2D.toEquiv p.1.1‖ < 1/2 at hx
      change ‖swarmPuncDiskDiffeo2D.toEquiv p.2.1‖ < 1/2 at hy
      rw [norm_swarmPuncDiskDiffeo2D] at hx hy
      have hxφ : φ p.1 = p.1 := Subtype.ext (swarmPuncDiskDiffeo2D_eq_id_of_norm_le hx.le)
      have hyφ : φ p.2 = p.2 := Subtype.ext (swarmPuncDiskDiffeo2D_eq_id_of_norm_le hy.le)
      rw [hxφ,hyφ] at he
      exact ⟨(hneq _ _).mp hp.1,he⟩
  let e : swarmV4OffsetPairs Qv i j v w ≃ S := {
    toFun := fun p => ⟨p.1,hset ▸ p.2⟩
    invFun := fun p => ⟨p.1,hset.symm ▸ p.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hsgn (p : swarmV4OffsetPairs Qv i j v w) :
      manifoldTransverseSign4D P.orient (discCoreMap4D D) (discCoreMap4D E)
        (e p).1.1.1 (e p).1.2.1 = swarmV4OffsetSign Qv i j v w p.1 := by
    obtain ⟨hx,hy⟩ := hraw p.1.1 p.1.2 p.2.1 p.2.2
    exact swarm_sign_congr_germ P.orient
      ((Qv.capSmooth i.1 i.2).swarm_parallel_coreMap_germ s₁ ho₁ hρ₁0 hρ₁ hx)
      ((Qv.capSmooth j.1 j.2).swarm_parallel_coreMap_germ s₂ ho₂ hρ₂0 hρ₂ hy)
  let B : SwarmFiniteOppositePairing S (fun p => manifoldTransverseSign4D P.orient
      (discCoreMap4D D) (discCoreMap4D E) p.1.1 p.2.1) :=
    A.toSwarmFiniteOppositePairing.transport e hsgn
  have hf (x : ClosedD2) (hx : ‖(x : Euc2)‖ ≤ 1/2) :
      swarmDiscSlice (Qv.capSmooth i.1 i.2).disc vv x = D.core x := by
    change (Qv.capSmooth i.1 i.2).disc.framing (x,vv) = D.core x
    rw [← (Qv.capSmooth i.1 i.2).disc.extMap_eq]
    exact ((Qv.capSmooth i.1 i.2).swarmParSubCap_core_central s₁ ho₁ hρ₁0 hρ₁ hx).symm
  have hg (x : ClosedD2) (hx : ‖(x : Euc2)‖ ≤ 1/2) :
      swarmDiscSlice (Qv.capSmooth j.1 j.2).disc ww x = E.core x := by
    change (Qv.capSmooth j.1 j.2).disc.framing (x,ww) = E.core x
    rw [← (Qv.capSmooth j.1 j.2).disc.extMap_eq]
    exact ((Qv.capSmooth j.1 j.2).swarmParSubCap_core_central s₂ ho₂ hρ₂0 hρ₂ hx).symm
  refine ⟨{ toSwarmFiniteOppositePairing := B, hit := fun p => p.2.2, fill := ?_ }⟩
  intro y
  let p := e.symm y
  obtain ⟨F,hF,hFC,hFS⟩ := A.fill p
  obtain ⟨hx,hy⟩ := hraw p.1.1 p.1.2 p.2.1 p.2.2
  obtain ⟨hx',hy'⟩ := hraw (A.inv p).1.1 (A.inv p).1.2 (A.inv p).2.1 (A.inv p).2.2
  have h₁' : D.core p.1.1 = E.core p.1.2 := (e p).2.2
  have h₂' : D.core (A.inv p).1.1 = E.core (A.inv p).1.2 := (e (A.inv p)).2.2
  have heq := swarm_whitneySegLoop_eq_of_central hf hg hx.le hx'.le hy.le hy'.le
    (A.hit p) (A.hit (A.inv p)) h₁' h₂'
  refine ⟨F,?_,hFC,hFS⟩
  intro z
  rw [hF,heq]
  rfl


end V4

/-- The actual two-round input radius gives all the headroom needed
for the controlled close-loop filling transfer at the requested
Stage 4 loop-fill radius. -/
theorem swarm_v4_twoRound_loopFill_budget (η : ControlRadius) (t : HalfLine) :
    stage4TwoRoundEta_v4 η t ≤
      chainControlRadius (stage4LoopFillRadius_A3 η) 3 (by omega) t :=
  (stage4TwoRoundEta_v4_le_piece η t).trans
    ((stage4PieceRadius_le_piping_A3 η t).trans
      (chainControlRadius_antitone_N (stage4LoopFillRadius_A3 η) (by omega) (by omega) (by omega) t))

/-- Exact radius specialization of the simultaneous filled pairing to
the v4 canonical receiver's actual two-round packet. -/
theorem swarm_v4_twoRound_filled_cap_thresholds
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η)) K ι}
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η) P) :
    ∃ ε : SwarmV4CapLabel Qv → ℝ,
      (∀ i, 0 < ε i ∧ ε i ≤ 1/4) ∧
      ∀ (i j : SwarmV4CapLabel Qv) (s₁ s₂ : Bool)
        {o₁ o₂ ρ₁ ρ₂ : ℝ} (ho₁ : |o₁| ≤ 1/2) (ho₂ : |o₂| ≤ 1/2)
        (hρ₁0 : 0 < ρ₁) (hρ₂0 : 0 < ρ₂) (hρ₁ : ρ₁ ≤ 1/32) (hρ₂ : ρ₂ ≤ 1/32),
        |o₁| < ε i → |o₂| < ε j →
        let D := ((Qv.capSmooth i.1 i.2).swarmParSubCap s₁ ho₁ hρ₁0 hρ₁).disc
        let E := ((Qv.capSmooth j.1 j.2).swarmParSubCap s₂ ho₂ hρ₂0 hρ₂).disc
        Nonempty (SwarmFilledPairing r (stage4LoopFillRadius_A3 η) Qv.Q.bodyObstacle_v4 D.core E.core
          {p : ClosedD2 × ClosedD2 | (i,p.1,o₁) ≠ (j,p.2,o₂) ∧ D.core p.1 = E.core p.2}
          (fun p => manifoldTransverseSign4D P.orient (discCoreMap4D D) (discCoreMap4D E)
            p.1.1 p.2.1)) :=
  swarm_v4_simultaneous_parallel_subcap_filled Qv _ (swarm_v4_twoRound_loopFill_budget η)

#print axioms swarm_v4_twoRound_loopFill_budget
#print axioms swarm_v4_twoRound_filled_cap_thresholds
#print axioms swarm_v4_pair_offset_filled
#print axioms swarm_v4_simultaneous_offset_filled
#print axioms swarm_v4_simultaneous_parallel_subcap_filled
#print axioms swarm_offset_filled_pairing_of_close_correspondence
#print axioms swarm_segment_slice_uniform
#print axioms swarm_whitneySegLoop_slice_uniform
#print axioms swarm_glue_disc_and_boundary_homotopy
#print axioms swarm_controlled_fill_stable_under_close_loops

end Poincare4DModern.Core
