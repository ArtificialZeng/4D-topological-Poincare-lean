import R3CGraftInhabit
import B7BPastedBranch

/-! Reproduction of the B7 part of ReviewRow34Counter.lean. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap Manifold ContDiff
namespace Poincare4D.Row34R3.B7Review
open Poincare4D
open Poincare4D.Row34R3
open Poincare4D.Thm51Rows34
open Poincare4D.PlacementContractR3
open Poincare4D.FiniteBranchingPlumbingTower
/-- 2. Purely topological reparametrization of any `Row34R3.SubTower G a` by any homeomorphism
`h` fixing every lower spine and the root mark setwise. No smoothness is checked by `SubTower`. -/
def reparametrizeSubTower {Q : LevelTree} {m : ℕ} {G : GeometricTower Q (m+1)}
    {a : PortIndex Q 0} (P : Row34R3.SubTower G a)
    (h : PlacementContractR3.Stage P.tree m ≃ₜ PlacementContractR3.Stage P.tree m)
    (hspine : ∀ j : Fin (m+1), h '' lowerSpine P.tower.spines j = lowerSpine P.tower.spines j)
    (hroot : h '' range (rootMark P.tree m) = range (rootMark P.tree m)) :
    Row34R3.SubTower G a where
  tree := P.tree
  tower := P.tower
  pin := P.pin
  into := P.into.comp ⟨h, h.continuous⟩
  embedding := P.embedding.comp h.isEmbedding
  range_eq := by
    change range (P.into ∘ h) = branchSet Q m a
    rw [range_comp, h.surjective.range_eq, image_univ, P.range_eq]
  spine_eq j := by
    change (P.into ∘ h) '' lowerSpine P.tower.spines j = _
    rw [image_comp, hspine j, P.spine_eq j]
    congr 1
    change range P.into = range (P.into ∘ h)
    rw [range_comp, h.surjective.range_eq, image_univ]
  root_eq := by
    change (P.into ∘ h) '' range (rootMark P.tree m) = _
    rw [image_comp, hroot, P.root_eq]

/-- 3. Elementary 4D V-crease obstruction: `S = {x | x 3 ≤ |x 0|}` (the image of `{x 3 ≤ 0}` under
the global homeomorphism `h(x) = (x 0, x 1, x 2, x 3 + |x 0|)`) cannot be locally mapped from
`{y | 0 ≤ y 0}` by any `C¹` diffeomorphism `φ`. Combined with `reparametrizeSubTower` and
`B7BPastedBranch.pasted_off_strip` (identity away from the depth-0 seam collar), this refutes
universal `graftTarget` over arbitrary `TopologicalSubTower`s. -/
def vCreaseSet : Set (Fin 4 → ℝ) := {x | x 3 ≤ |x 0|}

theorem vCrease_not_C1_halfSpace
    (φ : OpenPartialHomeomorph (Fin 4 → ℝ) (Fin 4 → ℝ))
    (L : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ))
    (h0src : (0 : Fin 4 → ℝ) ∈ φ.source)
    (hφ0 : φ 0 = 0)
    (hderiv : HasFDerivAt φ (L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) 0)
    (himage : ∀ y ∈ φ.source, φ y ∈ vCreaseSet ↔ 0 ≤ y 0) : False := by
  have h0tgt : (0 : Fin 4 → ℝ) ∈ φ.target := hφ0 ▸ φ.map_source h0src
  have h0symm : φ.symm 0 = 0 := (congrArg φ.symm hφ0.symm).trans (φ.left_inv h0src)
  have hInvDeriv : HasFDerivAt φ.symm (L.symm : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) 0 := by
    have hderiv' : HasFDerivAt φ (L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) (φ.symm 0) := by
      rwa [h0symm]
    exact hderiv'.of_local_left_inverse (φ.continuousAt_symm h0tgt)
      (Filter.eventuallyEq_of_mem (φ.open_target.mem_nhds h0tgt)
        (fun x hx => φ.right_inv hx))
  have hv_nonneg : ∀ (e : Fin 4 → ℝ), (∀ t : ℝ, 0 ≤ t → t • e ∈ vCreaseSet) → 0 ≤ (L.symm e) 0 := by
    intro e he
    have hlin : HasDerivAt (fun t : ℝ => t • e) e (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
    have hInv0 : HasFDerivAt φ.symm (L.symm : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) ((0 : ℝ) • e) := by
      simpa using hInvDeriv
    have hcomp := hInv0.comp_hasDerivAt (0 : ℝ) hlin
    have hray : HasDerivAt (fun t : ℝ => φ.symm (t • e) 0) ((L.symm e) 0) (0 : ℝ) :=
      hasDerivAt_pi.mp hcomp 0
    have hge : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ φ.symm (t • e) 0 := by
      have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t • e ∈ φ.target :=
        ((continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
          (by simpa using φ.open_target.mem_nhds h0tgt))
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht htpos
      have hys : φ.symm (t • e) ∈ φ.source := φ.map_target ht
      have hmemS : φ (φ.symm (t • e)) ∈ vCreaseSet := by
        rw [φ.right_inv ht]; exact he t (le_of_lt htpos)
      exact (himage _ hys).mp hmemS
    have hlim : Filter.Tendsto (fun t : ℝ => t⁻¹ * φ.symm (t • e) 0)
        (𝓝[>] (0 : ℝ)) (𝓝 ((L.symm e) 0)) := by
      have h := hasDerivWithinAt_iff_tendsto_slope.mp (hray.hasDerivWithinAt (s := Ioi 0))
      have hs : (Ioi (0 : ℝ) \ {0}) = Ioi (0 : ℝ) := by
        ext x; simp only [mem_sdiff, mem_Ioi, mem_singleton_iff]; exact ⟨fun h => h.1, fun h => ⟨h, ne_of_gt h⟩⟩
      rw [hs] at h
      refine h.congr (fun t => ?_)
      simp [slope_def_field, h0symm, div_eq_inv_mul]
    have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ * φ.symm (t • e) 0 := by
      filter_upwards [hge, self_mem_nhdsWithin] with t ht htpos
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt htpos)) ht
    exact ge_of_tendsto hlim hnonneg
  let e1 : Fin 4 → ℝ := ![1, 0, 0, 1]
  let e2 : Fin 4 → ℝ := ![-1, 0, 0, 1]
  have he1 : ∀ t : ℝ, 0 ≤ t → t • e1 ∈ vCreaseSet := by
    intro t ht
    change t * 1 ≤ |t * 1|
    rw [mul_one, abs_of_nonneg ht]
  have he2 : ∀ t : ℝ, 0 ≤ t → t • e2 ∈ vCreaseSet := by
    intro t ht
    change t * 1 ≤ |t * (-1)|
    rw [mul_one, mul_neg_one, abs_neg, abs_of_nonneg ht]
  let v : Fin 4 → ℝ := L.symm e1 + L.symm e2
  have hv0 : 0 ≤ v 0 := add_nonneg (hv_nonneg e1 he1) (hv_nonneg e2 he2)
  have hLv : L v = ![0, 0, 0, 2] := by
    change L (L.symm e1 + L.symm e2) = _
    rw [map_add, L.apply_symm_apply, L.apply_symm_apply]
    ext i; fin_cases i <;> norm_num [e1, e2]
  have hlinv : HasDerivAt (fun t : ℝ => t • v) v (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hderiv0 : HasFDerivAt φ (L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) ((0 : ℝ) • v) := by
    simpa using hderiv
  have hrayv := hderiv0.comp_hasDerivAt (0 : ℝ) hlinv
  have hcomp3 : HasDerivAt (fun t : ℝ => φ (t • v) 3) 2 (0 : ℝ) := by
    simpa [hLv] using hasDerivAt_pi.mp hrayv 3
  have hcomp0 : HasDerivAt (fun t : ℝ => φ (t • v) 0) 0 (0 : ℝ) := by
    simpa [hLv] using hasDerivAt_pi.mp hrayv 0
  have hs : (Ioi (0 : ℝ) \ {0}) = Ioi (0 : ℝ) := by
    ext x; simp only [mem_sdiff, mem_Ioi, mem_singleton_iff]; exact ⟨fun h => h.1, fun h => ⟨h, ne_of_gt h⟩⟩
  have hlim3 : Filter.Tendsto (fun t : ℝ => t⁻¹ * φ (t • v) 3) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp (hcomp3.hasDerivWithinAt (s := Ioi 0))
    rw [hs] at h
    refine h.congr (fun t => ?_)
    simp [slope_def_field, hφ0, div_eq_inv_mul]
  have hlim0 : Filter.Tendsto (fun t : ℝ => |t⁻¹ * φ (t • v) 0|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope.mp (hcomp0.hasDerivWithinAt (s := Ioi 0))).abs
    rw [hs, abs_zero] at h
    refine h.congr (fun t => ?_)
    simp [slope_def_field, hφ0, div_eq_inv_mul]
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t⁻¹ * φ (t • v) 3 ≤ |t⁻¹ * φ (t • v) 0| := by
    have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t • v ∈ φ.source :=
      ((continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
        (by simpa using φ.open_source.mem_nhds h0src))
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht htpos
    have htv0 : 0 ≤ (t • v) 0 := mul_nonneg (le_of_lt htpos) hv0
    have hS' : φ (t • v) 3 ≤ |φ (t • v) 0| := (himage _ ht).mpr htv0
    have hinv : 0 ≤ t⁻¹ := inv_nonneg.mpr (le_of_lt htpos)
    calc t⁻¹ * φ (t • v) 3 ≤ t⁻¹ * |φ (t • v) 0| := mul_le_mul_of_nonneg_left hS' hinv
      _ = |t⁻¹ * φ (t • v) 0| := by rw [abs_mul, abs_of_nonneg hinv]
  have h2le0 : (2 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto hlim3 hlim0 hle_ev
  linarith

private def creaseOffset (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => if i = 3 then |x 0| else 0

private theorem continuous_creaseOffset : Continuous creaseOffset := by
  apply continuous_pi
  intro i
  by_cases h : i = 3
  · simpa [creaseOffset,h] using (continuous_apply (0 : Fin 4) : Continuous fun x : Fin 4 → ℝ => x 0).abs
  · simpa [creaseOffset,h] using (continuous_const : Continuous fun _ : Fin 4 → ℝ => (0 : ℝ))

/-- The crease is produced by an explicit topological reparametrization
of the four-dimensional half-space. -/
def creaseShear : (Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ) where
  toFun x := x + creaseOffset x
  invFun x := x - creaseOffset x
  left_inv x := by
    have h : creaseOffset (x + creaseOffset x) = creaseOffset x := by
      funext i
      simp [creaseOffset]
    change x + creaseOffset x - creaseOffset (x + creaseOffset x) = x
    rw [h,add_sub_cancel_right]
  right_inv x := by
    have h : creaseOffset (x - creaseOffset x) = creaseOffset x := by
      funext i
      simp [creaseOffset]
    change x - creaseOffset x + creaseOffset (x - creaseOffset x) = x
    rw [h,sub_add_cancel]
  continuous_toFun := continuous_id.add continuous_creaseOffset
  continuous_invFun := continuous_id.sub continuous_creaseOffset

theorem creaseShear_read (x : Fin 4 → ℝ) :
    creaseShear x ∈ vCreaseSet ↔ x 3 ≤ 0 := by
  change x 3 + (if (3 : Fin 4) = 3 then |x 0| else 0) ≤
    |x 0 + (if (0 : Fin 4) = 3 then |x 0| else 0)| ↔ _
  simp

open SmoothStageLead SeamCompression Row4Design in
theorem pasted_image_off_strip {Q : LevelTree} {m : ℕ} {B : StageBase Q (m+1)}
    {s : SeamIndex Q (m+1)} {h lam : ℝ} (C : SeamCollar B s)
    (hh : 0 < h) (hhε : h < C.ε) (hp : 0 < lam) (hl : lam < 1) (hs : s.d = 0)
    (A : Set ↥(branchSet Q m (B7BBranch.seamPort s))) :
    let E := ((Subtype.val : ↥(branchSet Q m (B7BBranch.seamPort s)) → _) ⁻¹'
      B7BBranch.closedStripImage C h)ᶜ
    (B7BBranch.pasted C hh hhε hp hl hs) '' A ∩ E = A ∩ E := by
  intro E
  ext x
  constructor
  · rintro ⟨⟨y,hy,he⟩,hx⟩
    have hfix := B7BBranch.pasted_off_strip C hh hhε hp hl hs x hx
    have hyx := (B7BBranch.isEmbedding_pasted C hh hhε hp hl hs).injective (he.trans hfix.symm)
    exact ⟨hyx ▸ hy,hx⟩
  · rintro ⟨hx,hE⟩
    exact ⟨⟨x,hx,B7BBranch.pasted_off_strip C hh hhε hp hl hs x hE⟩,hE⟩

end Poincare4D.Row34R3.B7Review
