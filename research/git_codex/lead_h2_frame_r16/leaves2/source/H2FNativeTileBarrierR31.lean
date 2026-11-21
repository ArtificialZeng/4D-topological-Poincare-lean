import H2FNativeCutTileSeamR31

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open ProperCobordism Section10Skeleton NativeComparisonTransport B2S
open DifferentialGeometry.Topology.Morse.CellAttachment

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- On a regular path an exact compact tile cannot be entered on the
interior side of a locally invariant radius. This includes the lower
endpoint through closedness of the literal tile. -/
theorem tile_barrier_R31 {X : Type} [TopologicalSpace X] [T2Space X]
    (u : C(unitInterval,X)) {K G : Set X} (hK : IsCompact K) (hG : IsOpen G)
    (hKG : K ⊆ G) (radius : X → ℝ) (hRadius : ContinuousOn radius G) (r : ℝ)
    (hTile : ∀ t, u t ∈ G → radius (u t) ≤ r → u t ∈ K)
    (hConst : ∀ t, u t ∈ G → ∀ᶠ s in 𝓝 t, radius (u s) = radius (u t))
    (hbase : u 0 ∈ G → r ≤ radius (u 0)) :
    ∀ t, u t ∈ G → r ≤ radius (u t) := by
  intro t ht
  by_contra hb
  have hr : radius (u t) < r := not_le.mp hb
  let a := radius (u t)
  let radiusK : K → ℝ := fun x => radius x.val
  have hcK : Continuous radiusK := (continuousOn_iff_continuous_restrict.mp (hRadius.mono hKG))
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : Set K := radiusK ⁻¹' {a}
  have hF : IsCompact F := (isClosed_singleton.preimage hcK).isCompact
  let C : Set unitInterval := u ⁻¹' (Subtype.val '' F)
  have hCclosed : IsClosed C := (hF.image continuous_subtype_val).isClosed.preimage u.continuous
  have hCmem (s : unitInterval) : s ∈ C ↔ u s ∈ K ∧ radius (u s) = a := by
    constructor
    · rintro ⟨x,hx,he⟩
      exact ⟨he ▸ x.property, (congrArg radius he).symm.trans hx⟩
    · rintro ⟨hs,he⟩
      exact ⟨⟨u s,hs⟩,he,rfl⟩
  have hCopen : IsOpen C := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    obtain ⟨hsK,hsR⟩ := (hCmem s).1 hs
    have hsG := hKG hsK
    have hnear : ∀ᶠ s' in 𝓝 s, u s' ∈ G :=
      u.continuous.continuousAt (hG.mem_nhds hsG)
    filter_upwards [hnear,hConst s hsG] with s' hG' hRad'
    have he : radius (u s') = a := hRad'.trans hsR
    exact (hCmem s').2 ⟨hTile s' hG' (he.symm ▸ hr.le),he⟩
  have hAll := IsClopen.eq_univ ⟨hCclosed,hCopen⟩ ⟨t,(hCmem t).2 ⟨hTile t ht hr.le,rfl⟩⟩
  obtain ⟨h0K,h0⟩ := (hCmem 0).1 (hAll.symm ▸ mem_univ 0)
  have hstart := hbase (hKG h0K)
  rw [h0] at hstart
  exact hr.not_ge hstart

section Native
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z} {S : MorseState D} {p : Crit S}

/-- The local invariance only needs to hold inside the radius on which the
native Morse chart specifies the ascent field. -/
def nativeTileRoomR31 (p : Crit S) : Set (W U) :=
  let c := S.chart p.val p.property.1 p.property.2
  c.χ '' {y | morseNorm 5 y < c.r₀}

theorem nativeTileRoom_open_R31 (p : Crit S) : IsOpen (nativeTileRoomR31 p) := by
  let c := S.chart p.val p.property.1 p.property.2
  exact c.isOpen_image_of_lt (by linarith [c.hr₀,c.hr₀R,c.hRR'])

/-- Global chart placement and the lower-base check now suffice to get
the exact seam once the local invariance along the regular paths holds. -/
theorem nativeCutOnlyFoot_of_barrier_R31 (J : NativeCutR2 S p) {r : ℝ}
    (ht : NativeCutTileGeometryR31 J r)
    (hSmall : range J.cell ⊆ nativeTileRoomR31 p)
    (hRadius : ContinuousOn (nativeCutProductR31 S p) (nativeTileRoomR31 p))
    (hTile : ∀ t x, J.productCollar.collar (t,x) ∈ nativeTileRoomR31 p →
      nativeCutProductR31 S p (J.productCollar.collar (t,x)) ≤ r → J.productCollar.collar (t,x) ∈ range J.cell)
    (hConst : ∀ t x, J.productCollar.collar (t,x) ∈ nativeTileRoomR31 p →
      ∀ᶠ s in 𝓝 t, nativeCutProductR31 S p (J.productCollar.collar (s,x)) =
        nativeCutProductR31 S p (J.productCollar.collar (t,x)))
    (hBase : ∀ x : J.productCollar.base, x.val ∈ nativeTileRoomR31 p →
      r ≤ nativeCutProductR31 S p x.val) : NativeCutOnlyFootR3 J := by
  intro q hOld
  rw [J.before_eq] at hOld
  apply (ht.foot_iff q).2
  rcases hOld with h | ⟨⟨t,x⟩,he⟩
  · exact Or.inl (le_antisymm h.2 (ht.above_lower q))
  · have hr : J.productCollar.collar (t,x) ∈ nativeTileRoomR31 p := he.symm ▸ hSmall (mem_range_self q)
    let f : C(unitInterval,W U) := J.productCollar.collar.comp
      ⟨fun t => (t,x),continuous_id.prodMk continuous_const⟩
    have hf₀ : f 0 = x.val := J.productCollar.zero x
    have hout := tile_barrier_R31 f (isCompact_range J.cell.continuous)
      (nativeTileRoom_open_R31 p) hSmall _ hRadius r (fun t => hTile t x) (fun t => hConst t x)
      (fun h0 => by rw [hf₀] at h0 ⊢; exact hBase x h0) t hr
    exact Or.inr (le_antisymm (ht.product_le q) (he ▸ hout))

end Native
end Poincare4D.H2F
