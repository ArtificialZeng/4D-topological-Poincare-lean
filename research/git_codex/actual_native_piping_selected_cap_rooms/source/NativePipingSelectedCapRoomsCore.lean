import NativePipingSelectedCapRoomsLiteral
import ExteriorIsolation

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology

namespace Poincare4D.ActualNativePipingSelectedCapRooms
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualOriginalDiskIsolation (compact_complexLens)

theorem nativePipingSelectedCapRoomsTarget_holds : nativePipingSelectedCapRoomsTarget := by
  intro X _ _ R β g p y₀ y₁ hβ hg hp hy₀ hy₁ hne hHit K M hFinite hUnique
  let Bad : Set ℂ := (Prod.snd '' M) \ {y₀}
  have hBad : Bad.Finite := (hFinite.image Prod.snd).subset sdiff_subset
  have hyBad : y₀ ∉ Bad := fun h => h.2 (mem_singleton_iff.mpr rfl)
  let Front : Set ℂ := g ⁻¹' (β '' frontier complexLens)
  have hFrontCompact : IsCompact (frontier complexLens) :=
    compact_complexLens.of_isClosed_subset isClosed_frontier compact_complexLens.isClosed.frontier_subset
  have hFrontClosed : IsClosed Front := (hFrontCompact.image hβ).isClosed.preimage hg
  have hyFront : y₀ ∉ Front := by
    rintro ⟨z,hz,hzy⟩
    have he : z = p := hUnique z (compact_complexLens.isClosed.frontier_subset hz) (hzy.trans hHit.symm)
    have hFront : p ∈ frontier complexLens := he ▸ hz
    exact hFront.2 hp
  obtain ⟨V₀,V₁,hV₀,hV₁,hyV₀,hyV₁,hVDisj⟩ := t2_separation hne
  let U₀ := V₀ ∩ (ball (0 : ℂ) R ∩ (Frontᶜ ∩ Badᶜ))
  let U₁ := V₁ ∩ ball (0 : ℂ) R
  have hU₀ : IsOpen U₀ :=
    hV₀.inter (isOpen_ball.inter (hFrontClosed.isOpen_compl.inter hBad.isClosed.isOpen_compl))
  have hU₁ : IsOpen U₁ := hV₁.inter isOpen_ball
  have hFrontDisj : Disjoint U₀ Front := Set.disjoint_left.2 fun _ hz => hz.2.2.1
  refine ⟨U₀,U₁,hU₀,hU₁,⟨hyV₀,hy₀,hyFront,hyBad⟩,⟨hyV₁,hy₁⟩,
    fun _ hx => hx.2.1,inter_subset_right,hVDisj.mono inter_subset_left inter_subset_left,
    hFrontDisj,?_⟩
  intro z hz x hx he
  have hxy : x = y₀ := by
    by_contra hne'
    have hPair : (z,x) ∈ M := ⟨hz,hx.2,he⟩
    have hxBad : x ∈ Bad :=
      ⟨⟨(z,x),hPair,rfl⟩,fun h => hne' (mem_singleton_iff.mp h)⟩
    exact hx.1.2.2.2 hxBad
  have hzp : z = p :=
    hUnique z (interior_subset hz) (he.trans ((congrArg g hxy).trans hHit.symm))
  exact ⟨hzp,hxy⟩

end Poincare4D.ActualNativePipingSelectedCapRooms

#print axioms Poincare4D.ActualNativePipingSelectedCapRooms.nativePipingSelectedCapRoomsTarget_holds
