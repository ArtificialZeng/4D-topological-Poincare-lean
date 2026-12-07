import Poincare4DModern.Core.BKKPR15_16Stage3TwoScaleMoveFullGuides4D
import Poincare4DModern.Core.BKKPR15_16Stage3SphereStripPatchTransport4D
import Poincare4DModern.Core.BKKPR15_16Stage3MovingStripOldLabels4D

/-! Carry the verified full-guide model Whitney move all the way to
the genuine globally framed moving sphere in the actual source sheet.
The smooth homotopy is used for its extMap and the old normal coordinates
are uniformly thinned on the complement of the moved patch. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S)

/-- The rectangular patch, as a source-coordinate set. -/
def p1aSphereMoveRect (t s : ℝ) : Set (Euc 2) :=
  {p | |p 0| ≤ t ∧ |p 1| ≤ s}

lemma p1aSphereMoveRect_strict_mem_interior {p : Euc 2} {t s : ℝ}
    (h0 : |p 0| < t) (h1 : |p 1| < s) :
    p ∈ interior (p1aSphereMoveRect t s) := by
  let O : Set (Euc 2) := {q | |q 0| < t ∧ |q 1| < s}
  have hO : IsOpen O :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).continuous.abs continuous_const)
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hO.mem_nhds ⟨h0,h1⟩)
    (fun q hq => ⟨hq.1.le,hq.2.le⟩))

/-- Genuine full-guide Whitney move on the selected actual sphere.
Every signed set and local no-triple assertion comes from the compiled
model move, while regularity outside and on the full patch comes from
the actual smooth sphere replacement. -/
theorem Stage3MixedWhitneyArcs.exists_actual_sphere_move_full_guides
    (k : D.κ)
    {m : ℤ} {ρ_c r_W r_top : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1/4)
    (hrtop : r_top < ρ_c/4)
    {Φ : Euc4 → M}
    (hΦsm : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Φ
      (Metric.thickening ρ_c parabLensBdry4D))
    (hΦinj : InjOn Φ (Metric.thickening ρ_c parabLensBdry4D))
    (hΦbij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z))
    {Q : Set M} (hQ : IsClosed Q)
    {N : ℕ} (ext : Fin N → Euc 2 → M) (dom : Fin N → Set (Euc 2))
    (hExtsm : ∀ j, ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ (ext j))
    (hDomcompact : ∀ j, IsCompact (dom j))
    (W : CleanWhitneyState m r_W r_top Φ Q ext dom)
    (hSupport : Disjoint W.img_sub K)
    {A_F A_G : Set (Euc 2)} (hAF : IsCompact A_F) (hAG : IsCompact A_G)
    (hAFdom : MapsTo parabSheetF A_F (Metric.thickening ρ_c parabLensBdry4D))
    (hAGdom : MapsTo parabSheetG A_G (Metric.thickening ρ_c parabLensBdry4D))
    (hAFclear : ∀ p ∈ parabLensInt2D, ∀ q ∈ A_F,
      W.Ψ_W (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0]) ≠ Φ (parabSheetF q))
    (hAGclear : ∀ p ∈ parabLensInt2D, ∀ q ∈ A_G,
      W.Ψ_W (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0]) ≠ Φ (parabSheetG q))
    {t₁ s₁ : ℝ} (ht₁ : 0 < t₁) (hs₁ : 1 < s₁)
    (htBound : t₁ ≤ D.stripRadius k) (hsBound : s₁ ≤ 1+D.stripRadius k)
    (hPG : p1aSphereMoveRect t₁ s₁ ⊆ A_G)
    (hGmodel : ∀ q ∈ p1aSphereMoveRect t₁ s₁,
      (S.G₁ (D.pair k).sphere).core (D.sphereStripParam k q) = Φ (parabSheetG q))
    (hOldSupport : ∀ q ∈ p1aSphereMoveRect t₁ s₁,
      (S.G₁ (D.pair k).sphere).core (D.sphereStripParam k q) ∈ W.img_sub) :
    ∃ (t s : ℝ) (Gm : CInfFramedSphere M K) (f : Euc 2 → M),
      0 < t ∧ t ≤ t₁ ∧ 1 < s ∧ s ≤ s₁ ∧
      let PG := p1aSphereMoveRect t s
      let A := D.sphereStripParam k '' PG
      (∀ x : SphereS2, ∀ v : ClosedD2, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (Gm.framing (x,v)) ∘ sphereLocalFramedMap4D Gm x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x,v.1)))) ∧
      (∀ p ∈ PG, Gm.core (D.sphereStripParam k p) = f p) ∧
      (∀ x ∉ A, Gm.core x = (S.G₁ (D.pair k).sphere).core x) ∧
      (∀ x ∉ A, sphereLocalCoreMap4D Gm x =ᶠ[𝓝 (sphereLocalCoord4D x)]
        sphereLocalCoreMap4D (S.G₁ (D.pair k).sphere) x) ∧
      Set.range Gm.framing ⊆ Set.range (S.G₁ (D.pair k).sphere).framing ∪ W.img_sub ∧
      (S.G₁ (D.pair k).sphere).core '' A ⊆ W.img_sub ∧
      Gm.core '' A ⊆ W.img_sub ∧
      PG ⊆ A_G ∧
      (∀ p ∈ PG, f p ∉ Q) ∧
      (∀ p ∈ PG, ∀ q ∈ A_F, f p ≠ Φ (parabSheetF q)) ∧
      (∀ p ∈ PG, ∀ q ∈ A_G, f p = Φ (parabSheetG q) → p=q) ∧
      (∀ j, IsAlgebraicallyBalanced
        {py : Euc 2 × Euc 2 | py.1 ∈ PG ∧ py.2 ∈ dom j ∧ f py.1 = ext j py.2}
        (fun py => manifoldTransverseSign4D P.orient f (ext j) py.1 py.2)) ∧
      IsAlgebraicallyBalanced {pq : Euc 2 × Euc 2 | pq.1 ∈ PG ∧ pq.2 ∈ PG ∧ pq.1 ≠ pq.2 ∧ f pq.1 = f pq.2}
        (fun pq => manifoldTransverseSign4D P.orient f f pq.1 pq.2) ∧
      (∀ p₁ ∈ PG, ∀ p₂ ∈ PG, ∀ p₃ ∈ PG, p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
        f p₁ = f p₂ → f p₁ ≠ f p₃) ∧
      (∀ p₁ ∈ PG, ∀ p₂ ∈ PG, p₁ ≠ p₂ → f p₁ = f p₂ →
        ∀ j, ∀ y ∈ dom j, f p₁ ≠ ext j y) ∧
      (∀ p ∈ PG, ∀ j₁ j₂, ∀ y₁ ∈ dom j₁, ∀ y₂ ∈ dom j₂,
        (j₁ ≠ j₂ ∨ y₁ ≠ y₂) → f p = ext j₁ y₁ → f p ≠ ext j₂ y₂) ∧
      (∀ j p, p ∈ PG → ∀ y ∈ dom j, f p = ext j y →
        p ∈ interior PG ∧ y ∈ interior (dom j)) ∧
      (∀ p ∈ PG, ∀ q ∈ PG, p ≠ q → f p = f q →
        p ∈ interior PG ∧ q ∈ interior PG) := by
  let G := S.G₁ (D.pair k).sphere
  let φ := D.sphereStripHomeomorph k
  let f_B := D.currentSphereStrip k G
  let UB : Set Euc4 := {z | ‖(euc4ToEuc2Prod z).2‖ < 1}
  have hUB : IsOpen UB := isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const
  have hReg := D.currentSphereStrip_regular k G (S.G₁_bij (D.pair k).sphere)
  have hUBdom : {z : Euc4 | |z 0| ≤ t₁ ∧ |z 1| ≤ s₁ ∧ z 2 = 0 ∧ z 3 = 0} ⊆ UB := by
    intro z hz
    have hv : (euc4ToEuc2Prod z).2 = 0 := by
      ext i; fin_cases i <;> change z _ = 0
      · exact hz.2.2.1
      · exact hz.2.2.2
    change ‖(euc4ToEuc2Prod z).2‖ < 1
    rw [hv,norm_zero]; norm_num
  have hBcore (t s : ℝ) (ht : |t| ≤ t₁) (hs : |s| ≤ s₁) :
      f_B (WithLp.toLp 2 ![t,s,(0:ℝ),0]) = Φ (parabSheetG (WithLp.toLp 2 ![t,s])) := by
    let q : Euc 2 := WithLp.toLp 2 ![t,s]
    have he : (WithLp.toLp 2 ![t,s,(0:ℝ),0] : Euc4) = euc2ProdToEuc4 (q,0) := by
      ext i; fin_cases i <;> rfl
    rw [he]
    unfold f_B Stage3MixedWhitneyArcs.currentSphereStrip
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact (G.extMap_eq (D.sphereStripParam k q) ⟨0,mem_closedBall_self zero_le_one⟩).trans
      (hGmodel q ⟨ht,hs⟩)
  obtain ⟨t,s,η,UP,Ucol,fmv,ht,htle,hs,hsle,hη0,hη1,hUP,hPGUP,hUcol,hbdry,
    hfmvsm,hfmvbij,hcol,⟨H,hHsm,hHone,hHzero,hHcol⟩,hImg,
    hNoQ,hNoF,hNoG,_,hExt,hSelf,hn1,hn2,hn3,hExtInt,hSelfInt⟩ :=
    whitney_move_twoScale_core_full_guides_with_homotopy_4d P.orient
      hρc0 hρc1 hrtop hΦsm hΦinj hΦbij hQ hExtsm hDomcompact W
      hAF hAG hAFdom hAGdom hAFclear hAGclear ht₁ hs₁ hUB
      hReg.1.contMDiffOn (fun z hz => hReg.2 z hz.le) hUBdom hBcore
  let PG := p1aSphereMoveRect t s
  let A := D.sphereStripParam k '' PG
  let f : Euc 2 → M := fun p => fmv (WithLp.toLp 2 ![p 0,p 1,(0:ℝ),0])
  have hΦcd : ContDiff ℝ ∞ φ := (D.sphereStripBase_regular k).1
  have hΦinv : ContDiff ℝ ∞ φ.symm := D.sphereStripInv_smooth k
  obtain ⟨Gm,hGb,hGpatch,hGoff,hGcoreoff,hGrange,hGgerm,_⟩ :=
    replaceSphereByMovedPatch4D G (S.G₁_bij (D.pair k).sphere) (D.sphereNorth k) φ
      hΦcd hΦinv ht hs hη0 hη1 hUP hPGUP hUcol hbdry hSupport
      hHsm hHone
      (fun τ hτ z hz => by
        rw [hHzero τ hτ z hz]
        simp only [f_B,Stage3MixedWhitneyArcs.currentSphereStrip,euc4ToEuc2Prod_euc2ProdToEuc4]
        rfl)
      (fun τ z hz => by
        rw [hHcol τ z hz]
        simp only [f_B,Stage3MixedWhitneyArcs.currentSphereStrip,euc4ToEuc2Prod_euc2ProdToEuc4]
        rfl)
      hfmvbij hImg
  have hGcore (p : Euc 2) (hp : p ∈ PG) : Gm.core (D.sphereStripParam k p) = f p := by
    have he := hGpatch p hp (⟨0,mem_closedBall_self zero_le_one⟩ : ClosedD2)
    change Gm.core (D.sphereStripParam k p) = _ at he
    have hz : (WithLp.toLp 2 ![p 0,p 1,(0:ℝ),0] : Euc4) = euc2ProdToEuc4 (p,0) := by
      ext i; fin_cases i <;> rfl
    exact he.trans (congrArg fmv hz).symm
  have hOld (x : SphereS2) (hx : x ∉ A) :
      x.1 ∉ (fun p => sphereReflectTo (D.sphereNorth k) (sphereS2HemispherePlus (φ p))) '' PG := by
    rintro ⟨p,hp,he⟩
    exact hx ⟨p,hp,Subtype.ext he⟩
  have hPsub : PG ⊆ p1aSphereMoveRect t₁ s₁ :=
    fun p hp => ⟨hp.1.trans htle,hp.2.trans hsle⟩
  refine ⟨t,s,Gm,f,ht,htle,hs,hsle,hGb,hGcore,
    fun x hx => hGcoreoff x (hOld x hx),fun x hx => hGgerm x (hOld x hx),
    hGrange,?_,?_,hPsub.trans hPG,hNoQ,hNoF,hNoG,hExt,hSelf,hn1,hn2,hn3,?_,?_⟩
  · rintro y ⟨x,⟨p,hp,rfl⟩,rfl⟩
    exact hOldSupport p (hPsub hp)
  · rintro y ⟨x,⟨p,hp,rfl⟩,rfl⟩
    rw [hGcore p hp]
    apply hImg
    · exact hp.1
    · exact hp.2
    · change ‖(0:Euc 2)‖ ≤ 1; simp
  · intro j p hp y hy he
    obtain ⟨hp0,hp1,hyint⟩ := hExtInt j p hp y hy he
    exact ⟨p1aSphereMoveRect_strict_mem_interior hp0 hp1,hyint⟩
  · intro p hp q hq hne he
    obtain ⟨hpint,hqint⟩ := hSelfInt p hp q hq hne he
    exact ⟨p1aSphereMoveRect_strict_mem_interior hpint.1 hpint.2,
      p1aSphereMoveRect_strict_mem_interior hqint.1 hqint.2⟩

end
#print axioms Stage3MixedWhitneyArcs.exists_actual_sphere_move_full_guides
end Poincare4DModern.Core
