import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_FiniteBodySurgery4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_OddBatch4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Compact interior packets for body-relative shell scheduling.
Full cap ranges cannot themselves be the compacta passed to an open
neighborhood lemma with the old bodies forbidden: they include the
attaching seams. Local finiteness and foreign-seam clearance allow
one to truncate every cap while retaining all inter-cap contacts. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

section Packets
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M}

def sepTruncatedFrame {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (a : ℝ) : Set M :=
  C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ a}

theorem sepTruncatedFrame_compact {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (a : ℝ) : IsCompact (sepTruncatedFrame C a) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact (isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))
    continuous_const).isCompact.image C.disc.framing.continuous

/-- Simultaneously choose strictly interior compact subframes
containing every cross-contact, not just the finitely many generic
core crossings. The untouched outer collars avoid all other full frames. -/
theorem sepFamily_compactInteriorPackets
    {J : Type} (b : J → FramedDiskBoundary M K)
    (C : ∀ j, SmoothCap4D (b j))
    (hLF : LocallyFinite (fun j => range (C j).disc.framing))
    (hBdy : ∀ i j, i ≠ j → Disjoint (range (C i).disc.framing) (range (b j).map))
    (U : J → Set M)
    (hU : ∀ j, (C j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U j) :
    ∃ a : J → ℝ, (∀ j, 0 < a j ∧ a j < 1) ∧
      (∀ j, IsCompact (sepTruncatedFrame (C j) (a j))) ∧
      LocallyFinite (fun j => sepTruncatedFrame (C j) (a j)) ∧
      (∀ j, sepTruncatedFrame (C j) (a j) ⊆ U j) ∧
      (∀ i j, i ≠ j →
        range (C i).disc.framing ∩ range (C j).disc.framing ⊆
          sepTruncatedFrame (C i) (a i) ∩ sepTruncatedFrame (C j) (a j)) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let R (i : J) : Set M := ⋃ j : {j : J // j ≠ i}, range (C j.1).disc.framing
  have hR (i : J) : IsClosed (R i) :=
    (hLF.comp_injective Subtype.val_injective).isClosed_iUnion
      fun j => (isCompact_range (C j.1).disc.framing.continuous).isClosed
  let X (i : J) : Set StandardHandle := (C i).disc.framing ⁻¹' R i
  have hX (i : J) : IsCompact (X i) :=
    ((hR i).preimage (C i).disc.framing.continuous).isCompact
  have hXnorm (i : J) (p : StandardHandle) (hp : p ∈ X i) : ‖(p.1 : Euc2)‖ < 1 := by
    by_contra h
    have he : ‖(p.1 : Euc2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (le_of_not_gt h)
    let q : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr he⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hp
    exact Set.disjoint_left.mp (hBdy j.1 i j.2) hj
      ⟨q,((C i).disc.agrees_boundary q).symm⟩
  have hCut (i : J) : ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      ∀ p ∈ X i, ‖(p.1 : Euc2)‖ ≤ a := by
    rcases (X i).eq_empty_or_nonempty with hEmpty | hne
    · refine ⟨1/2,by norm_num,by norm_num,?_⟩
      intro p hp
      rw [hEmpty] at hp
      exact hp.elim
    · obtain ⟨p,hp,hMax⟩ := (hX i).exists_isMaxOn hne
        (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)).continuousOn
      have hp1 := hXnorm i p hp
      have hp0 : 0 ≤ ‖(p.1 : Euc2)‖ := norm_nonneg _
      refine ⟨(‖(p.1 : Euc2)‖+1)/2,by linarith,by linarith,?_⟩
      intro q hq
      have hle : ‖(q.1 : Euc2)‖ ≤ ‖(p.1 : Euc2)‖ := hMax hq
      linarith
  choose a ha0 ha1 hCut' using hCut
  refine ⟨a,fun j => ⟨ha0 j,ha1 j⟩,fun j => sepTruncatedFrame_compact (C j) (a j),
    hLF.subset (fun _ => image_subset_range _ _),?_,?_⟩
  · intro j x hx
    obtain ⟨p,hp,rfl⟩ := hx
    exact hU j ⟨p,mem_ball_zero_iff.mpr (lt_of_le_of_lt hp (ha1 j)),rfl⟩
  · intro i j hij x hx
    obtain ⟨p,hp⟩ := hx.1
    obtain ⟨q,hq⟩ := hx.2
    have hpx : p ∈ X i := by
      change (C i).disc.framing p ∈ R i
      rw [hp]
      exact mem_iUnion.mpr ⟨⟨j,hij.symm⟩,hx.2⟩
    have hqx : q ∈ X j := by
      change (C j).disc.framing q ∈ R j
      rw [hq]
      exact mem_iUnion.mpr ⟨⟨i,hij⟩,hx.1⟩
    exact ⟨⟨p,hCut' i p hpx,hp⟩,⟨q,hCut' j q hqx,hq⟩⟩

end Packets

section V3
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- Actual V3 cap packets admit compact interior truncation within
the body/dual/obstacle-free surgery bands. A cross-grope intersection
is present in both packets, so cross-odd clearance of the original
frames is equivalent to clearance of the compact interior packets.
This does not claim that Round 0 has created such clearance. -/
theorem sepV3_compactInteriorPackets
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (Cgen : ∀ k, V3PreparedTransverseCaps Q k)
    (hNsmall : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀)
    (hBody : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)) :
    ∃ (a : ∀ k, Height2CapIndex (G_W k) → ℝ) (A : OG.κ → Set M),
      (∀ k i, 0 < a k i ∧ a k i < 1) ∧
      (∀ k, A k = ⋃ i, sepTruncatedFrame ((Cgen k).cap i) (a k i)) ∧
      (∀ k, IsCompact (A k)) ∧ LocallyFinite A ∧
      (∀ k, A k ⊆ sepSurgeryOpen Q k) ∧
      (∀ k l, k ≠ l → ∀ i j,
        range ((Cgen k).cap i).disc.framing ∩ range ((Cgen l).cap j).disc.framing ⊆ A k ∩ A l) := by
  classical
  let J := Σ k, Height2CapIndex (G_W k)
  let b (j : J) := height2CapBoundary (G_W j.1) j.2
  let C (j : J) := (Cgen j.1).cap j.2
  have hLF : LocallyFinite (fun j : J => range (C j).disc.framing) := by
    intro x
    obtain ⟨V,hV,hF⟩ := hNlf x
    refine ⟨V,hV,?_⟩
    have hP : (Sigma.fst : J → OG.κ) ⁻¹' {k | (N₀ k ∩ V).Nonempty} |>.Finite := by
      apply hF.preimage'
      intro k _
      apply ((finite_univ : (univ : Set (Height2CapIndex (G_W k))).Finite).image
        (Sigma.mk k)).subset
      rintro ⟨l,i⟩ hl
      change l = k at hl
      subst l
      exact ⟨i,trivial,rfl⟩
    apply hP.subset
    rintro ⟨k,i⟩ ⟨y,hy,hVy⟩
    exact ⟨y,(Cgen k).cap_sub i hy,hVy⟩
  obtain ⟨a,ha,hComp,_hALF,hSub,hCross⟩ :=
    sepFamily_compactInteriorPackets b C hLF
      (sepPrepared_caps_disjoint_other_boundary Cgen hBody)
      (fun j => sepSurgeryOpen Q j.1)
      (fun j => sepV3_prepared_openBase_in_surgeryOpen Q Cgen hNsmall hGW j.1 j.2)
  let A (k : OG.κ) := ⋃ i : Height2CapIndex (G_W k), sepTruncatedFrame (C ⟨k,i⟩) (a ⟨k,i⟩)
  refine ⟨fun k i => a ⟨k,i⟩,A,fun k i => ha ⟨k,i⟩,fun _ => rfl,?_,?_,?_,?_⟩
  · intro k
    exact isCompact_iUnion fun i => hComp ⟨k,i⟩
  · apply hNlf.subset
    intro k
    apply iUnion_subset
    intro i
    exact (image_subset_range _ _).trans ((Cgen k).cap_sub i)
  · intro k
    exact iUnion_subset fun i => hSub ⟨k,i⟩
  · intro k l hkl i j
    exact (hCross ⟨k,i⟩ ⟨l,j⟩ (fun h => hkl (congrArg Sigma.fst h))).trans
      (inter_subset_inter
        (subset_iUnion (fun t : Height2CapIndex (G_W k) => sepTruncatedFrame (C ⟨k,t⟩) (a ⟨k,t⟩)) i)
        (subset_iUnion (fun t : Height2CapIndex (G_W l) => sepTruncatedFrame (C ⟨l,t⟩) (a ⟨l,t⟩)) j))


/-- Actual Round 1 open neighborhoods for compact interior packets
*after* they have been made cross-odd-disjoint and clear of the closed
Round 0 output Z₀. The protected set includes all old thick bodies,
all Q dual frames and the full exterior obstacle. Even packets are
discarded before applying the scheduling lemma, so Z₀ may contain
the entire even-round output. -/
theorem sepOdd_roundOneOpen_of_clearInteriorPackets
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀)
    (A : OG.κ → Set M) (hAc : ∀ k, IsCompact (A k))
    (hALF : LocallyFinite A) (hA : ∀ k, A k ⊆ sepSurgeryOpen Q k)
    (Z₀ : Set M) (hZ₀ : IsClosed Z₀)
    (hClear₀ : ∀ k, sepGropeShell OG k % 2 = 1 → Disjoint (A k) Z₀)
    (hPw : ∀ k l, sepGropeShell OG k % 2 = 1 → sepGropeShell OG l % 2 = 1 →
      sepGropeShell OG k ≠ sepGropeShell OG l → Disjoint (A k) (A l)) :
    ∃ V : ℕ → Set M,
      (∀ q, IsOpen (V q)) ∧ (∀ q, sepOddCarrier OG A q ⊆ V q) ∧
      (∀ q, V q ⊆ r ⁻¹' sepOddBand δ_out q) ∧
      (∀ q, Disjoint (V q) OG.obstacleWExt) ∧
      (∀ q k, Disjoint (V q) (G_W k).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ q k, Disjoint (V q) (range (Q.dual k).framing)) ∧
      (∀ q, Disjoint (V q) Z₀) ∧
      Pairwise (fun q q' => Disjoint (V q) (V q')) ∧
      (∀ q, HasControlDiameter r δ_out (V q)) := by
  classical
  let B : Set M := ⋃ l, (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  let D : Set M := ⋃ l, range (Q.dual l).framing
  let Z := ((OG.obstacleWExt ∪ B) ∪ D) ∪ Z₀
  have hBc : IsClosed B :=
    (hNlf.subset fun l => (G_W l).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans (hGW l)).isClosed_iUnion
      fun l => (G_W l).isCompact_bodyCarrier_v2.isClosed
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hDc : IsClosed D :=
    (hNlf.subset fun l => (Q.dual_sub l).trans interior_subset).isClosed_iUnion
      fun l => (isCompact_range (Q.dual l).framing.continuous).isClosed
  have hZc : IsClosed Z := ((OG.isClosed_obstacleWExt.union hBc).union hDc).union hZ₀
  let A' (k : OG.κ) := if sepGropeShell OG k % 2 = 1 then A k else ∅
  have hA'sub (k : OG.κ) : A' k ⊆ A k := by
    dsimp [A']; split_ifs <;> simp
  have hA'c (k : OG.κ) : IsCompact (A' k) := by
    dsimp [A']; split_ifs
    · exact hAc k
    · exact isCompact_empty
  have hClear (k : OG.κ) : Disjoint (A' k) Z := by
    by_cases hk : sepGropeShell OG k % 2 = 1
    · have hEq : A' k = A k := ite_eq_left hk
      rw [hEq,Set.disjoint_left]
      intro x hx hz
      have hs := hA k hx
      rcases hz with (((ho|hb)|hd)|h0)
      · exact hs.1.2 ho
      · exact hs.2 (Or.inl hb)
      · exact hs.2 (Or.inr hd)
      · exact Set.disjoint_left.mp (hClear₀ k hk) hx h0
    · simp [A',hk]
  have hBand (k : OG.κ) : A' k ⊆ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k) :=
    fun _ hx => (hA k (hA'sub k hx)).1.1
  obtain ⟨V,hVo,hAV,hVZ,hVPw,hSmall⟩ :=
    sepOddCarrier_roundOneOpen hGW hNlf A' hA'c (hALF.subset hA'sub) Z hZc hClear hBand
      (fun k l hk hl hkl => (hPw k l hk hl hkl).mono (hA'sub k) (hA'sub l))
  have hEq (q : ℕ) : sepOddCarrier OG A' q = sepOddCarrier OG A q := by
    unfold sepOddCarrier
    apply iUnion_congr
    intro k
    have he := k.2
    have hk : sepGropeShell OG k.1 % 2 = 1 := by omega
    exact ite_eq_left hk
  refine ⟨V,hVo,fun q => by rw [← hEq q]; exact hAV q,
    fun q x hx => (hVZ q hx).1,?_,?_,?_,?_,hVPw,hSmall⟩
  · intro q
    exact Set.disjoint_left.mpr fun x hx ho => (hVZ q hx).2 (Or.inl (Or.inl (Or.inl ho)))
  · intro q k
    exact Set.disjoint_left.mpr fun x hx hb =>
      (hVZ q hx).2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k,hb⟩))))
  · intro q k
    exact Set.disjoint_left.mpr fun x hx hd =>
      (hVZ q hx).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨k,hd⟩)))
  · intro q
    exact Set.disjoint_left.mpr fun x hx h0 => (hVZ q hx).2 (Or.inr h0)

end V3
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.sepTruncatedFrame_compact
#print axioms Poincare4DModern.Core.sepFamily_compactInteriorPackets
#print axioms Poincare4DModern.Core.sepV3_compactInteriorPackets

#print axioms Poincare4DModern.Core.sepOdd_roundOneOpen_of_clearInteriorPackets
