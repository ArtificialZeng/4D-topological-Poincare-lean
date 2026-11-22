import B7RootMotion
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Thinning via the frozen original root cylinder and the exact compact retained set. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.B7Thinning
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount rootVertex)
open PlacementContractR3 (Stage GeometricTower connecting)
open PlacementContract (BlockSpine negativeFace positiveFace ActualCore)
open CassonDesignRealization.ArbitraryTree (RootHandle nodeBlock isClosedEmbedding_nodeBlock)
open SmoothStageLead SeamCompression
open DifferentialGeometry.Topology
open MappingCylinderHomotopy (freeEnd freeEnd_apply)

variable {Q : LevelTree}

/-- The exact closed attaching disk with the specified compressed normal bound. -/
def compressedFace (Q : LevelTree) (lam : PortIndex Q 0 → ℝ)
    (hp : ∀ a, 0 < lam a) (hl : ∀ a, lam a < 1) (k : RootPort Q) : Set (RootPositive Q) :=
  range (fun p => rootAttach Q k (compressMark (lam (rootPort Q k)) (hp _) (hl _) p))

/-- The prescribed scale-one locus in the original positive face. -/
def retained (Q : LevelTree) (lam : PortIndex Q 0 → ℝ)
    (hp : ∀ a, 0 < lam a) (hl : ∀ a, lam a < 1) : Set (RootPositive Q) :=
  (⋃ k, compressedFace Q lam hp hl k) ∪ {p | p.val ∈ negativeFace (RootSign Q)}

private theorem continuous_compressMark {n : ℕ} (lam : ℝ) (hp : 0 < lam) (hl : lam < 1) :
    Continuous (compressMark (n := n) lam hp hl) := by
  have hn : Continuous (fun p : FiniteKinkPorts.OuterTorus n => (p.2 : ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  have hc : Continuous (fun p : FiniteKinkPorts.OuterTorus n => lam • (p.2 : ℂ)) := by
    exact (continuous_const : Continuous (fun _ : FiniteKinkPorts.OuterTorus n => lam)).smul hn
  exact continuous_fst.prodMk (hc.subtype_mk _)

private theorem continuous_rootAttach (Q : LevelTree) (k : RootPort Q) :
    Continuous (rootAttach Q k) :=
  (CoreFramedTubeBridge.isClosedEmbedding_explicitAttachMap (RootSign Q)
    (fun j => childCount Q 0 (rootPort Q j)) k).continuous.subtype_mk _

theorem isCompact_retained (Q : LevelTree) (lam : PortIndex Q 0 → ℝ)
    (hp : ∀ a, 0 < lam a) (hl : ∀ a, lam a < 1) : IsCompact (retained Q lam hp hl) := by
  have hNeg : IsClosed (negativeFace (RootSign Q)) :=
    (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark _).isClosed_range
  let : CompactSpace (RootPositive Q) := isCompact_iff_compactSpace.mp
    (isClosed_closure.isCompact : IsCompact (positiveFace (RootSign Q)))
  exact (isCompact_iUnion fun k : RootPort Q => isCompact_range
    ((continuous_rootAttach Q k).comp (continuous_compressMark (lam _) (hp _) (hl _)))).union
    (hNeg.preimage continuous_subtype_val).isCompact

/-- A positive scale whose scale-one locus is exactly the specified compact set. -/
structure RootScale (Q : LevelTree) (K : Set (RootPositive Q)) where
  scale : C(RootPositive Q, ℝ)
  pos : ∀ a, 0 < scale a
  le_one : ∀ a, scale a ≤ 1
  eq_one : ∀ a, scale a = 1 ↔ a ∈ K

/-- Use the genuine metric of the original compact root handle, pulled back by its
original block embedding. The empty retained set uses the constant half scale. -/
def rootScale (Q : LevelTree) (K : Set (RootPositive Q)) (hK : IsCompact K) :
    RootScale Q K := by
  classical
  let j := fun a : RootPositive Q => nodeBlock Q 0 (rootVertex Q) a.val
  have hj : Continuous j := (nodeBlock Q 0 (rootVertex Q)).continuous.comp continuous_subtype_val
  have hi : Function.Injective j :=
    (isClosedEmbedding_nodeBlock Q 0 (rootVertex Q)).injective.comp Subtype.val_injective
  let D : Set (RootHandle Q) := j '' K
  have hd : IsClosed D := (hK.image hj).isClosed
  by_cases hn : K.Nonempty
  · let g := fun a : RootPositive Q => infDist (j a) D
    have hg : Continuous g := (continuous_infDist_pt D).comp hj
    have he (a : RootPositive Q) : g a = 0 ↔ a ∈ K := by
      change infDist (j a) D = 0 ↔ a ∈ K
      rw [← hd.mem_iff_infDist_zero (hn.image j)]
      constructor
      · rintro ⟨b,hb,he⟩
        exact (hi he) ▸ hb
      · exact fun ha => ⟨a,ha,rfl⟩
    have hpos (a : RootPositive Q) : 0 < 1 + g a :=
      add_pos_of_pos_of_nonneg zero_lt_one infDist_nonneg
    let ρ : C(RootPositive Q, ℝ) :=
      ⟨fun a => 1 / (1 + g a), continuous_const.div (continuous_const.add hg)
        (fun a => (hpos a).ne')⟩
    refine ⟨ρ, fun a => div_pos zero_lt_one (hpos a), ?_, ?_⟩
    · intro a
      change 1 / (1 + g a) ≤ 1
      have hnn : 0 ≤ g a := infDist_nonneg
      exact (div_le_iff₀ (hpos a)).2 (by linarith)
    · intro a
      change 1 / (1 + g a) = 1 ↔ a ∈ K
      rw [← he a, div_eq_iff (hpos a).ne']
      constructor <;> intro h <;> linarith
  · have hE : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    exact ⟨ContinuousMap.const _ (1/2), fun _ => by norm_num,
      fun _ => by norm_num, fun a => by norm_num [hE]⟩

/-- The exact original root block presentation passed by the geometric tower. -/
def rootSpine (G : GeometricTower Q 3) : BlockSpine (RootSign Q) :=
  G.spines.block 0 (rootVertex Q)

variable (lam : PortIndex Q 0 → ℝ) (hp : ∀ a, 0 < lam a) (hl : ∀ a, lam a < 1)

/-- Root-block producer with pointwise marked, negative, core, and connecting equations. -/
structure RootThinning (G : GeometricTower Q 3) where
  map : C(RootBlock Q, RootBlock Q)
  embedding : IsEmbedding map
  positive_range : ∀ a : RootPositive Q, a.val ∈ range map ↔ a ∈ retained Q lam hp hl
  mark : ∀ k p, map (rootAttach Q k p).val =
    (rootAttach Q k (compressMark (lam (rootPort Q k)) (hp _) (hl _) p)).val
  negative : ∀ a ∈ negativeFace (RootSign Q), map a = a
  core : ∀ c : ActualCore (RootSign Q), map c.val = c.val
  connecting_fixed : ∀ k z t, map (connecting G.spines 0 (rootPort Q k) (z,t)) =
    connecting G.spines 0 (rootPort Q k) (z,t)

/-- The real original root-block embedding, with angular time equal to cylinder height and
with the vertical scale applied after the angular motion. -/
def rootThinning (G : GeometricTower Q 3) {B : StageBase Q 3}
    (C : ∀ i : B7Parent.RootSeam Q 3, SeamCollar B i.val) : RootThinning lam hp hl G := by
  let S := rootSpine G
  let f := S.collapse
  let H := rootMotion C lam hp hl
  let d := rootScale Q (retained Q lam hp hl) (isCompact_retained Q lam hp hl)
  let σ := (Homeomorph.prodComm (RootPositive Q) unitInterval).trans
    (H.move.trans (Homeomorph.prodComm unitInterval (RootPositive Q)))
  have hσ₀ (a : RootPositive Q) : σ (a,0) = (a,0) := by
    change ((H.move (0,a)).2, (H.move (0,a)).1) = _
    rw [H.zero]
  have hσ (a : RootPositive Q) (t : unitInterval) (h : H.move (t,a) = (t,a)) :
      σ (a,t) = (a,t) := by
    change ((H.move (t,a)).2, (H.move (t,a)).1) = _
    rw [h]
  let U := angularCylinder f σ hσ₀
  let V := verticalCylinder f d.scale d.pos d.le_one
  let map : C(RootBlock Q,RootBlock Q) :=
    ⟨fun a => S.cylinder (V (U (S.cylinder.symm a))),
      S.cylinder.continuous.comp (V.continuous.comp (U.continuous.comp S.cylinder.symm.continuous))⟩
  have hmap (x : MappingCylinder f) : map (S.cylinder x) = S.cylinder (V (U x)) := by
    change S.cylinder (V (U (S.cylinder.symm (S.cylinder x)))) = _
    rw [Homeomorph.symm_apply_apply]
  have hcore (c : ActualCore (RootSign Q)) : map c.val = c.val := by
    have hc := S.core_eq c
    rw [← hc, hmap]
    rfl
  have hline (a : RootPositive Q) (t : unitInterval)
      (hH : H.move (t,a) = (t,a)) (hd : d.scale a = 1) :
      map (S.cylinder (mappingCylinderProduct f (a,t))) =
        S.cylinder (mappingCylinderProduct f (a,t)) := by
    rw [hmap]
    change S.cylinder (V (mappingCylinderProduct f (σ (a,t)))) = _
    rw [hσ a t hH]
    exact congrArg S.cylinder (verticalCylinder_fixed f d.scale d.pos d.le_one (a,t) hd)
  refine ⟨map, ?_, ?_, ?_, ?_, hcore, ?_⟩
  · let : CompactSpace (MappingCylinder f) := S.cylinder.symm.compactSpace
    let : T2Space (MappingCylinder f) := S.cylinder.symm.t2Space
    exact S.cylinder.isEmbedding.comp ((isEmbedding_verticalCylinder f d.scale d.pos d.le_one).comp
      (U.isEmbedding.comp S.cylinder.symm.isEmbedding))
  · intro a
    rw [← d.eq_one a, ← freeEnd_mem_vertical_range f d.scale d.pos d.le_one a]
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨U (S.cylinder.symm x), S.cylinder.injective ?_⟩
      exact hx.trans (S.boundary_eq a).symm
    · rintro ⟨x,hx⟩
      refine ⟨S.cylinder (U.symm x), ?_⟩
      rw [hmap, Homeomorph.apply_symm_apply]
      exact (congrArg S.cylinder hx).trans (S.boundary_eq a)
  · intro k p
    let a := rootAttach Q k p
    let b := rootAttach Q k (compressMark (lam (rootPort Q k)) (hp _) (hl _) p)
    have hs : σ (a,1) = (b,1) := by
      change ((H.move (1,a)).2,(H.move (1,a)).1) = _
      rw [H.mark k p]
    have hb : d.scale b = 1 := (d.eq_one b).2 (Or.inl (mem_iUnion.mpr ⟨k,p,rfl⟩))
    change map a.val = b.val
    rw [← S.boundary_eq a, hmap]
    change S.cylinder (V (mappingCylinderProduct f (σ (a,1)))) = b.val
    rw [hs, verticalCylinder_fixed f d.scale d.pos d.le_one (b,1) hb]
    exact S.boundary_eq b
  · intro x hx
    rw [← S.negative_eq] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rcases hz with hz | hz
    · obtain ⟨⟨a,t⟩,ha,rfl⟩ := hz
      exact hline a t (H.negative t a ha.1) ((d.eq_one a).2 (Or.inr ha.1))
    · obtain ⟨c,_,rfl⟩ := hz
      exact (congrArg map (S.core_eq c)).trans (hcore c) |>.trans (S.core_eq c).symm
  · intro k z t
    let p : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q k)) :=
      (z,GlobalPlumbingCore.normalZero)
    let a := rootAttach Q k p
    have he : G.spines.edge 0 (rootPort Q k) z = a :=
      Subtype.ext (G.spines.edge_eq 0 (rootPort Q k) z)
    have hz : (p.2 : ℂ) = 0 := rfl
    have hc : compressMark (lam (rootPort Q k)) (hp _) (hl _) p = p :=
      Prod.ext rfl (Subtype.ext (by change lam (rootPort Q k) • (p.2 : ℂ) = p.2.val; rw [hz, smul_zero]))
    have hr : d.scale a = 1 := (d.eq_one a).2 (Or.inl (mem_iUnion.mpr ⟨k,p,congrArg (rootAttach Q k) hc⟩))
    change map (S.cylinder (mappingCylinderProduct f (G.spines.edge 0 (rootPort Q k) z,t))) =
       S.cylinder (mappingCylinderProduct f (G.spines.edge 0 (rootPort Q k) z,t))
    rw [he]
    exact hline a t (H.normal_zero t k p hz) hr

/-- The original stage inclusion of the thinned root block. -/
def RootThinning.into {G : GeometricTower Q 3} (T : RootThinning lam hp hl G) :
    C(RootBlock Q,Stage Q 3) :=
  (rootIn Q).comp T.map

theorem RootThinning.into_embedding {G : GeometricTower Q 3} (T : RootThinning lam hp hl G) :
    IsEmbedding (T.into lam hp hl) :=
  (isEmbedding_blockIn Q 3 0 (Nat.zero_le 3) (rootVertex Q)).comp T.embedding

end Poincare4D.B7Thinning
