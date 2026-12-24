import Submission.P4D.Port436
import Submission.P4D.PhysicalNormCharts
import Submission.P4D.CompressedProtectedChart

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual expanded derived charts in the round physical models. The original
compressed chart has free radius 1/2, so a REAL ambient half-scaling is included. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyExpandedDerivedChart EdwardsKirbyDerivedHandlePair

namespace LashofNormChartBridge

def freeHalf (k : ℕ) : SupFactors k ≃ₜ SupFactors k :=
  (Homeomorph.refl _).prodCongr (Homeomorph.smulOfNeZero (1/2 : ℝ) (by norm_num))

def compressedRoundCoordinates (k : ℕ) : RoundFactors k ≃ₜ SupFactors k :=
  (roundProduct k).symm.trans (freeHalf k)

@[simp] theorem compressedRoundCoordinates_fst_norm (k : ℕ) (x : RoundFactors k) :
    ‖(compressedRoundCoordinates k x).1‖ = ‖x.1‖ :=
  norm_roundProduct_symm_fst k x

@[simp] theorem compressedRoundCoordinates_snd_norm (k : ℕ) (x : RoundFactors k) :
    ‖(compressedRoundCoordinates k x).2‖ = (1/2 : ℝ) * ‖x.2‖ := by
  change ‖(1/2 : ℝ) • ((roundProduct k).symm x).2‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2),
    norm_roundProduct_symm_snd]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {s : Finset E} (hs : s ∈ K.faces)

include hs

/-- The actual existing derived-cell chart becomes an expanded AMBIENT chart
on round factors. The entire core and attaching trace, not merely their
abstract homeomorphism types, have the stated original physical images. -/
theorem exists_round_protected_expanded_chart {k : ℕ}
    (hdim : Module.finrank ℝ E = 4)
    (hK : IsCombinatorialManifoldWithBoundary 4 K)
    (hsB : s ∉ (boundaryComplex 4 K).faces) (hcard : s.card = k+1) (hk : k ≤ 4)
    (U V D : Set E) (hU : IsOpen U) (hV : IsOpen V) (hD : IsClosed D)
    (hAU : (derivedNeighborhoodCell K s).space ⊆ U)
    (hAD : Disjoint (derivedNeighborhoodCell K s).space D)
    (hBV : lowerTrace K s ⊆ V) :
    ∃ c : OpenPartialHomeomorph (RoundFactors k) E,
      c.source = univ ∧
      (∀ p, c p ∈ actualOpenStar K s) ∧
      (∀ p, c p ∈ U ∧ c p ∉ D) ∧
      (∀ p, ‖p.1‖ = 1 → c p ∈ V) ∧
      (∀ p, c p ∈ (derivedNeighborhoodCell K s).space ↔ p ∈ roundCore k) ∧
      (∀ p, c p ∈ lowerTrace K s ↔ p ∈ roundAttaching k) ∧
      c '' roundCore k = (derivedNeighborhoodCell K s).space ∧
      c '' roundAttaching k = lowerTrace K s ∧
      (∀ p, ‖p.1‖ ≤ 1 →
        (c p ∈ ⋃ t ∈ {t ∈ K.faces | t.card < s.card}, (derivedNeighborhoodCell K t).space ↔
          c p ∈ lowerTrace K s)) ∧
      (∀ p t, t ∈ K.faces → t.card = s.card → t ≠ s →
        c p ∉ (derivedNeighborhoodCell K t).space) := by
  obtain ⟨c₀,hsrc,hstar,hwhole,hside,hcell,htrace,himage,hprev,hsame⟩ :=
    exists_protected_expanded_chart K hs hdim hK hsB hcard hk U V D hU hV hD hAU hAD hBV
  let B := compressedRoundCoordinates k
  let F : RoundFactors k → E := fun p => c₀ (B p)
  have hF : IsOpenEmbedding F := (c₀.isOpenEmbedding hsrc).comp B.isOpenEmbedding
  let c := hF.toOpenPartialHomeomorph F
  have hc (p : RoundFactors k) : c p = c₀ (B p) := rfl
  have hhalf (p : RoundFactors k) : ‖(B p).2‖ ≤ 1/2 ↔ ‖p.2‖ ≤ 1 := by
    rw [show B = compressedRoundCoordinates k from rfl,compressedRoundCoordinates_snd_norm]
    constructor <;> intro h <;> linarith
  have hcell' (p : RoundFactors k) : c p ∈ (derivedNeighborhoodCell K s).space ↔
      p ∈ roundCore k := by
    rw [hc,hcell,show ‖(B p).1‖ = ‖p.1‖ from compressedRoundCoordinates_fst_norm k p,hhalf]
    rfl
  have htrace' (p : RoundFactors k) : c p ∈ lowerTrace K s ↔ p ∈ roundAttaching k := by
    rw [hc,htrace,show ‖(B p).1‖ = ‖p.1‖ from compressedRoundCoordinates_fst_norm k p,hhalf]
    rfl
  refine ⟨c,rfl,(fun p => hstar (B p)),(fun p => hwhole (B p)),?_,hcell',htrace',?_,?_,?_,?_⟩
  · intro p hp
    exact hside (B p) ((compressedRoundCoordinates_fst_norm k p).trans hp)
  · apply Subset.antisymm
    · rintro y ⟨p,hp,rfl⟩
      exact (hcell' p).mpr hp
    · intro y hy
      obtain ⟨q,hq,hqy⟩ := himage.symm ▸ hy
      have heq : c (B.symm q) = y := by rw [hc,B.apply_symm_apply]; exact hqy
      exact ⟨B.symm q,(hcell' _).mp (heq.symm ▸ hy),heq⟩
  · apply Subset.antisymm
    · rintro y ⟨p,hp,rfl⟩
      exact (htrace' p).mpr hp
    · intro y hy
      have hcellY : y ∈ (derivedNeighborhoodCell K s).space := hy.1
      obtain ⟨q,hq,hqy⟩ := himage.symm ▸ hcellY
      have heq : c (B.symm q) = y := by rw [hc,B.apply_symm_apply]; exact hqy
      exact ⟨B.symm q,(htrace' _).mp (heq.symm ▸ hy),heq⟩
  · intro p hp
    exact hprev (B p) ((compressedRoundCoordinates_fst_norm k p).trans_le hp)
  · intro p t ht htc hts
    exact hsame (B p) t ht htc hts

/-- The index-one consumer on the ORIGINAL Euclidean4 model. The other three
round-factor domains are definitionally their literal physical model spaces. -/
theorem exists_one_protected_expanded_chart
    (hdim : Module.finrank ℝ E = 4)
    (hK : IsCombinatorialManifoldWithBoundary 4 K)
    (hsB : s ∉ (boundaryComplex 4 K).faces) (hcard : s.card = 2)
    (U V D : Set E) (hU : IsOpen U) (hV : IsOpen V) (hD : IsClosed D)
    (hAU : (derivedNeighborhoodCell K s).space ⊆ U)
    (hAD : Disjoint (derivedNeighborhoodCell K s).space D)
    (hBV : lowerTrace K s ⊆ V) :
    ∃ c : OpenPartialHomeomorph Poincare4D.Euclidean4 E,
      c.source = univ ∧
      (∀ p, c p ∈ actualOpenStar K s) ∧
      (∀ p, c p ∈ U ∧ c p ∉ D) ∧
      (∀ p, |p 0| = 1 → c p ∈ V) ∧
      (∀ p, c p ∈ (derivedNeighborhoodCell K s).space ↔ p ∈ LashofHandleContract.handleCore) ∧
      (∀ p, c p ∈ lowerTrace K s ↔ p ∈ LashofHandleContract.attaching) ∧
      c '' LashofHandleContract.handleCore = (derivedNeighborhoodCell K s).space ∧
      c '' LashofHandleContract.attaching = lowerTrace K s := by
  obtain ⟨c₀,hsrc,hstar,hwhole,hside,hcell,htrace,himage,himageB,_hprev,_hsame⟩ :=
    exists_round_protected_expanded_chart K hs hdim hK hsB hcard (by norm_num : 1 ≤ 4)
      U V D hU hV hD hAU hAD hBV
  let F : Poincare4D.Euclidean4 → E := fun p => c₀ (oneToRound p)
  have hF : IsOpenEmbedding F := (c₀.isOpenEmbedding hsrc).comp oneToRound.isOpenEmbedding
  let c := hF.toOpenPartialHomeomorph F
  have hc (p : Poincare4D.Euclidean4) : c p = c₀ (oneToRound p) := rfl
  have hcell' (p : Poincare4D.Euclidean4) : c p ∈ (derivedNeighborhoodCell K s).space ↔
      p ∈ LashofHandleContract.handleCore := by
    rw [hc,hcell]
    change (‖(oneToRound p).1‖ ≤ 1 ∧ ‖(oneToRound p).2‖ ≤ 1) ↔ _
    rw [oneToRound_fst_norm,oneToRound_snd_norm]
    rfl
  have htrace' (p : Poincare4D.Euclidean4) : c p ∈ lowerTrace K s ↔
      p ∈ LashofHandleContract.attaching := by
    rw [hc,htrace]
    change (‖(oneToRound p).1‖ = 1 ∧ ‖(oneToRound p).2‖ ≤ 1) ↔ _
    rw [oneToRound_fst_norm,oneToRound_snd_norm]
    rfl
  refine ⟨c,rfl,(fun p => hstar (oneToRound p)),(fun p => hwhole (oneToRound p)),
    (fun p hp => hside (oneToRound p) ((oneToRound_fst_norm p).trans hp)),hcell',htrace',?_,?_⟩
  · apply Subset.antisymm
    · rintro y ⟨p,hp,rfl⟩
      exact (hcell' p).mpr hp
    · intro y hy
      obtain ⟨q,_hq,hqy⟩ := himage.symm ▸ hy
      have heq : c (oneToRound.symm q) = y := by
        rw [hc,oneToRound.apply_symm_apply]
        exact hqy
      exact ⟨oneToRound.symm q,(hcell' _).mp (heq.symm ▸ hy),heq⟩
  · apply Subset.antisymm
    · rintro y ⟨p,hp,rfl⟩
      exact (htrace' p).mpr hp
    · intro y hy
      obtain ⟨q,_hq,hqy⟩ := himageB.symm ▸ hy
      have heq : c (oneToRound.symm q) = y := by
        rw [hc,oneToRound.apply_symm_apply]
        exact hqy
      exact ⟨oneToRound.symm q,(htrace' _).mp (heq.symm ▸ hy),heq⟩

end LashofNormChartBridge
