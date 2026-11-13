import H2R5LemmasR21
import H2R5Sanity

/-!
LEAD-CL-H2-EXPORT-R5, revision 2.1. Sanity only. Original theorem INCOMPLETE.
All on the no-handle product chunk `([0,1] × S³) × [0,1]` of `H2R5Sanity`.
* R2: for the non-stationary `slabEquivalence` the R2.1 middle level is the top of the
  CHUNK and meets the chunk's side; the R5 middle level of the core is `P × {3/4}`.
* R4: a `BoundaryCollar` of `W ⊤`; the quarter slab `P × [0,1/4]` is a `CarvedSlab`; the
  pushed-off quarter core `P × [1/4,1/2]` meets it only in `slab.upper ∩ core.lower`.
* R5: `MiddleLevelRegular productChunk` (no handles, so no intersection points).
NOT instantiated: anything needing a smooth `W U` or an `OriginalRealization`.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H2R5.Sanity
open Section10Skeleton ProperCobordism
open TriadContractR5.Cylinder (P X)
open TriadContractR51.Cylinder (noHandles51)

/-! ### R2 -/

theorem slab_middleLevel : slabEquivalence.middleLevel = productChunk.imageTriad.upper := by
  rw [slabEquivalence.upper_eq, CollarSlabEquivalence.middleLevel]
  congr 1
  ext x; constructor
  · rintro ⟨b,hb,rfl⟩; exact hb
  · intro hx; exact ⟨x,hx,rfl⟩

/-- The R2.1 middle level meets the side of the legacy chunk. -/
theorem slab_middleLevel_meets_side :
    (slabEquivalence.middleLevel ∩ productChunk.imageTriad.side).Nonempty := by
  have hu : (((0, TriadContractR5.Cylinder.spherePoint), 1) : X) ∈
      noHandles51.filtration.middleFaces.upper := rfl
  have hs : (((0, TriadContractR5.Cylinder.spherePoint), 1) : X) ∈
      noHandles51.sides.middleSide := Or.inl rfl
  exact ⟨_, slabEquivalence.middleLevel_side (C := slabCore) _ hu hs⟩

/-- The R5 form (middle level of the CORE) misses the side of the legacy chunk's top:
its points have height `3/4`, not `1`. -/
theorem slabCore_middleUpper_height (w : W (⊤ : Opens P)) (hw : w ∈ slabCore.middleUpper) :
    ((w.val.2 : unitInterval) : ℝ) = 3/4 := by
  obtain ⟨b,hb,rfl⟩ := hw
  have hb1 : (b : X).2 = 1 := hb
  have h2 : ((((slabCore.middleMap b).val.2 : unitInterval)) : ℝ) =
      (1 - ((0 : unitInterval) : ℝ)) * (1/4 + ((b : X).2 : ℝ)/2) + ((0 : unitInterval) : ℝ) * (b : X).2 := rfl
  have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
  have h1 : (((1 : unitInterval)) : ℝ) = 1 := rfl
  rw [h2, h0, hb1, h1]; norm_num

/-! ### R5 -/

/-- The product chunk has the regular middle level structure: its transport is a
vertical compression, and there is no handle. -/
def productChunk_middleLevelRegular : MiddleLevelRegular productChunk where
  level_embedding := by
    intro t
    have : CompactSpace productChunk.spaces.X := productChunk.triad.compact
    have : CompactSpace productChunk.spaces.B := productChunk.triad.compact
    have : CompactSpace ↑productChunk.triad.filtration.middleFaces.upper :=
      isCompact_iff_compactSpace.mp
        productChunk.triad.filtration.middleFaces.upper_closed.isCompact
    have hcont : Continuous (productChunk.levelTransport t) :=
      productChunk.final.continuous.comp
        (productChunk.triad.regular.middle_transport.continuous.comp (by fun_prop))
    refine hcont.isClosedEmbedding ?_
    intro b b' h
    have h' : (noHandles51.regular.middle_transport (t,b.val)) =
        (noHandles51.regular.middle_transport (t,b'.val)) :=
      productChunk.final_embedding.injective h
    have hb : (b.val : X).2 = 1 := b.property
    have hb' : (b'.val : X).2 = 1 := b'.property
    have h0 := congrArg Prod.fst h'
    have h1 : (b.val : X).1 = (b'.val : X).1 := h0
    apply Subtype.ext
    exact Prod.ext h1 (hb.trans hb'.symm)
  hits := fun k _ => Fin.elim0 k
  exact_hits := fun k _ => Fin.elim0 k
  transverse := fun k _ => Fin.elim0 k
  sign := fun k _ => Fin.elim0 k
  sign_unit := fun k _ => Fin.elim0 k
  incidence_eq := fun k _ => Fin.elim0 k

theorem middleLevelRegular_nonempty : Nonempty (MiddleLevelRegular productChunk) :=
  ⟨productChunk_middleLevelRegular⟩

/-! ### R4 -/

/-- Quarter-height realization `(p,t) ↦ (p, c + t/4)`, for `c ∈ [0,3/4]`. -/
def quarter (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 3/4) (t : unitInterval) : unitInterval :=
  ⟨c + (t : ℝ)/4, by
    have ht := t.property
    constructor <;> linarith [ht.1, ht.2, hc.1, hc.2]⟩

def quarterFinal (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 3/4) : C(X, W (⊤ : Opens P)) :=
  ⟨fun z => ⟨(z.1, quarter c hc z.2), Or.inr trivial⟩,
    Continuous.subtype_mk (by unfold quarter; fun_prop) _⟩

theorem quarterFinal_height (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 3/4) (x : X) :
    (((quarterFinal c hc x).val.2 : unitInterval) : ℝ) = c + (x.2 : ℝ)/4 := rfl

def quarterChunk (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 3/4) : CanonicalPresentationR5 (⊤ : Opens P) where
  spaces := spaces
  triad := noHandles51
  final := quarterFinal c hc
  final_embedding := by
    have : CompactSpace X := noHandles51.compact
    refine (quarterFinal c hc).continuous.isClosedEmbedding ?_
    intro x y h
    have h1 : x.1 = y.1 := congrArg (fun w : W (⊤ : Opens P) => w.val.1) h
    have h2 := congrArg (fun w : W (⊤ : Opens P) => ((w.val.2 : unitInterval) : ℝ)) h
    simp only [quarterFinal_height] at h2
    exact Prod.ext h1 (Subtype.ext (by linarith))

/-- The legacy slab `P × [0,1/4]` and the pushed-off core `P × [1/4,1/2]`. -/
def slabTriad : RelTriad (⊤ : Opens P) := (quarterChunk 0 (by norm_num)).imageTriad
def pushedCore : CanonicalPresentationR5 (⊤ : Opens P) := quarterChunk (1/4) (by norm_num)

instance : CompactSpace ((⊤ : Opens P) : Type) :=
  (IsClosed.isClosedEmbedding_subtypeVal (s := ((⊤ : Opens P) : Set P)) (by simp)).compactSpace

/-- Collar height: `a/8` from the bottom, `1 - a/8` from the top. -/
def collarHeight (z : (P ⊕ (⊤ : Opens P)) × Set.Icc (0:ℝ) 2) : unitInterval :=
  ⟨Sum.elim (fun _ => (z.2 : ℝ)/8) (fun _ => 1 - (z.2 : ℝ)/8) z.1, by
    have ha := z.2.property
    rcases z with ⟨m | m, a⟩
    · exact ⟨by simp only [Sum.elim_inl]; linarith [ha.1],
        by simp only [Sum.elim_inl]; linarith [ha.2]⟩
    · exact ⟨by simp only [Sum.elim_inr]; linarith [ha.2],
        by simp only [Sum.elim_inr]; linarith [ha.1]⟩⟩

theorem collarHeight_continuous : Continuous collarHeight := by
  refine Continuous.subtype_mk ?_ _
  have h : (fun z : (P ⊕ (⊤ : Opens P)) × Set.Icc (0:ℝ) 2 =>
      Sum.elim (fun _ => (z.2 : ℝ)/8) (fun _ => 1 - (z.2 : ℝ)/8) z.1) =
      fun z => Sum.elim (fun _ : P => (0:ℝ)) (fun _ : (⊤ : Opens P) => (1:ℝ)) z.1 +
        (1 - 2 * Sum.elim (fun _ : P => (0:ℝ)) (fun _ : (⊤ : Opens P) => (1:ℝ)) z.1) *
          ((z.2 : ℝ)/8) := by
    funext z
    rcases z with ⟨m | m, a⟩
    · simp
    · simp only [Sum.elim_inr]; ring
  rw [h]
  have hσ : Continuous (Sum.elim (fun _ : P => (0:ℝ)) (fun _ : (⊤ : Opens P) => (1:ℝ))) :=
    Continuous.sumElim continuous_const continuous_const
  fun_prop

def collarMap : C((P ⊕ (⊤ : Opens P)) × Set.Icc (0:ℝ) 2, W (⊤ : Opens P)) :=
  ⟨fun z => ⟨(Sum.elim id Subtype.val z.1, collarHeight z), Or.inr trivial⟩,
    Continuous.subtype_mk (((Continuous.sumElim continuous_id continuous_subtype_val).comp
      continuous_fst).prodMk collarHeight_continuous) _⟩

theorem collarMap_inl (p : P) (a : Set.Icc (0:ℝ) 2) :
    (((collarMap (Sum.inl p, a)).val.2 : unitInterval) : ℝ) = (a : ℝ)/8 := rfl
theorem collarMap_inr (u : (⊤ : Opens P)) (a : Set.Icc (0:ℝ) 2) :
    (((collarMap (Sum.inr u, a)).val.2 : unitInterval) : ℝ) = 1 - (a : ℝ)/8 := rfl

theorem collarMap_injective : Injective collarMap := by
  rintro ⟨m,a⟩ ⟨m',a'⟩ h
  have h1 : Sum.elim id Subtype.val m = Sum.elim id Subtype.val m' :=
    congrArg (fun w : W (⊤ : Opens P) => w.val.1) h
  have h2 := congrArg (fun w : W (⊤ : Opens P) => ((w.val.2 : unitInterval) : ℝ)) h
  have ha := a.property; have ha' := a'.property
  rcases m with p | u <;> rcases m' with p' | u'
  · simp only [collarMap_inl] at h2
    exact Prod.ext (congrArg Sum.inl h1) (Subtype.ext (by linarith))
  · simp only [collarMap_inl, collarMap_inr] at h2; linarith [ha.2, ha'.2]
  · simp only [collarMap_inl, collarMap_inr] at h2; linarith [ha.2, ha'.2]
  · simp only [collarMap_inr] at h2
    exact Prod.ext (congrArg Sum.inr (Subtype.ext h1)) (Subtype.ext (by linarith))

/-- ONE fixed collar of the boundary of `W ⊤`. -/
def collar : BoundaryCollar (⊤ : Opens P) where
  map := collarMap
  embedding := (collarMap.continuous.isClosedEmbedding collarMap_injective).isEmbedding
  base_bottom := by
    intro p
    apply Subtype.ext
    refine Prod.ext rfl (Subtype.ext ?_)
    change ((0:ℝ))/8 = _
    simp [bottom]
  base_top := by
    intro u
    apply Subtype.ext
    refine Prod.ext rfl (Subtype.ext ?_)
    change 1 - ((0:ℝ))/8 = _
    simp [top]

theorem quarterFinal_eq (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 3/4) (w : W (⊤ : Opens P)) (t : unitInterval)
    (h : ((w.val.2 : unitInterval) : ℝ) = c + (t : ℝ)/4) : quarterFinal c hc (w.val.1, t) = w :=
  Subtype.ext (Prod.ext rfl (Subtype.ext h.symm))

theorem quarter_carrier_bounds (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 3/4) (w : W (⊤ : Opens P))
    (hw : w ∈ (quarterChunk c hc).carrier) :
    c ≤ ((w.val.2 : unitInterval) : ℝ) ∧ ((w.val.2 : unitInterval) : ℝ) ≤ c + 1/4 := by
  obtain ⟨x,rfl⟩ := hw
  have ht := x.2.property
  have h : ((((quarterChunk c hc).final x).val.2 : unitInterval) : ℝ) = c + (x.2 : ℝ)/4 := rfl
  rw [h]; constructor <;> linarith [ht.1, ht.2]

/-- PUSH-OFF: the legacy slab and the core pushed off along the collar meet only in the
upper face of the slab and the lower face of the core. -/
theorem slab_pushedCore_incidence :
    slabTriad.carrier ∩ pushedCore.carrier ⊆ slabTriad.upper ∩ pushedCore.lower := by
  rintro w ⟨hs,hc⟩
  have h1 := quarter_carrier_bounds 0 (by norm_num) w hs
  have h2 := quarter_carrier_bounds (1/4) (by norm_num) w hc
  have hw : ((w.val.2 : unitInterval) : ℝ) = 1/4 := by linarith [h1.2, h2.1]
  constructor
  · refine ⟨(w.val.1, 1), rfl, quarterFinal_eq 0 _ w 1 ?_⟩
    rw [hw]; norm_num
  · refine ⟨(w.val.1, 0), rfl, quarterFinal_eq (1/4) _ w 0 ?_⟩
    rw [hw]; norm_num

theorem collar_inl_eq (p : P) (a : Set.Icc (0:ℝ) 2) (t : unitInterval)
    (h : (a : ℝ)/8 = (t : ℝ)/4) :
    collarMap (Sum.inl p, a) = quarterFinal 0 (by norm_num) (p,t) :=
  Subtype.ext (Prod.ext rfl (Subtype.ext (by
    change (a : ℝ)/8 = 0 + (t : ℝ)/4
    linarith)))

/-- R4 SANITY: the legacy slab `P × [0,1/4]` is carved out of the fixed collar, over the
whole bottom, between the collar heights `0` and `2`. -/
def slabCarved : CarvedSlab collar slabTriad where
  base := range Sum.inl
  lo := ⟨0, by norm_num⟩
  hi := ⟨2, by norm_num⟩
  lo_lt := Subtype.mk_lt_mk.mpr (by norm_num)
  base_compact := isCompact_range continuous_inl
  carrier_eq := by
    ext w; constructor
    · rintro ⟨x,rfl⟩
      have ht := x.2.property
      refine ⟨(Sum.inl x.1, ⟨2 * (x.2 : ℝ), by constructor <;> linarith [ht.1, ht.2]⟩),
        ⟨⟨x.1,rfl⟩, ⟨Subtype.mk_le_mk.mpr (by linarith [ht.1]),
          Subtype.mk_le_mk.mpr (by linarith [ht.2])⟩⟩, ?_⟩
      exact collar_inl_eq x.1 _ x.2 (by change (2 * (x.2 : ℝ))/8 = _; ring)
    · rintro ⟨⟨m,a⟩, ⟨⟨p,rfl⟩,-⟩, rfl⟩
      have ha := a.property
      exact ⟨(p, ⟨(a : ℝ)/2, by constructor <;> linarith [ha.1, ha.2]⟩),
        (collar_inl_eq p a _ (by change (a : ℝ)/8 = ((a : ℝ)/2)/4; ring)).symm⟩
  faces_eq := by
    refine Or.inl ⟨?_, ?_⟩
    · ext w; constructor
      · rintro ⟨x,hx,rfl⟩
        have hx0 : (x.2 : ℝ) = 0 := congrArg Subtype.val (show x.2 = 0 from hx)
        exact ⟨(Sum.inl x.1, ⟨0, by norm_num⟩), ⟨⟨x.1,rfl⟩, rfl⟩,
          collar_inl_eq x.1 _ x.2 (by change (0:ℝ)/8 = _; rw [hx0]; norm_num)⟩
      · rintro ⟨⟨m,a⟩, ⟨⟨p,rfl⟩,ha⟩, rfl⟩
        have ha0 : (a : ℝ) = 0 := congrArg Subtype.val (show a = ⟨0, _⟩ from ha)
        exact ⟨(p, 0), rfl, (collar_inl_eq p a 0 (by
          rw [ha0]; change (0:ℝ)/8 = (0:ℝ)/4; norm_num)).symm⟩
    · ext w; constructor
      · rintro ⟨x,hx,rfl⟩
        have hx1 : (x.2 : ℝ) = 1 := congrArg Subtype.val (show x.2 = 1 from hx)
        exact ⟨(Sum.inl x.1, ⟨2, by norm_num⟩), ⟨⟨x.1,rfl⟩, rfl⟩,
          collar_inl_eq x.1 _ x.2 (by change (2:ℝ)/8 = _; rw [hx1]; norm_num)⟩
      · rintro ⟨⟨m,a⟩, ⟨⟨p,rfl⟩,ha⟩, rfl⟩
        have ha2 : (a : ℝ) = 2 := congrArg Subtype.val (show a = ⟨2, _⟩ from ha)
        exact ⟨(p, 1), rfl, (collar_inl_eq p a 1 (by
          rw [ha2]; change (2:ℝ)/8 = (1:ℝ)/4; norm_num)).symm⟩
  side_lines := by
    rintro m a ⟨x,hx,hxe⟩ a' -
    have h1 : x.1 = Sum.elim id Subtype.val m :=
      congrArg (fun w : W (⊤ : Opens P) => w.val.1) hxe
    have h2 := congrArg (fun w : W (⊤ : Opens P) => ((w.val.2 : unitInterval) : ℝ)) hxe
    have ht := x.2.property; have ha := a.property; have ha' := a'.property
    rcases m with p | u
    · have hp : x.1 = p := h1
      refine ⟨(p, ⟨(a' : ℝ)/2, by constructor <;> linarith [ha'.1, ha'.2]⟩), ?_,
        (collar_inl_eq p a' _ (by change (a' : ℝ)/8 = ((a' : ℝ)/2)/4; ring)).symm⟩
      exact hp ▸ hx
    · exfalso
      have h3 : (0:ℝ) + (x.2 : ℝ)/4 = 1 - (a : ℝ)/8 := h2
      linarith [ht.2, ha.2]

theorem carvedSlab_nonempty : Nonempty (CarvedSlab collar slabTriad) := ⟨slabCarved⟩

end Poincare4D.H2R5.Sanity
