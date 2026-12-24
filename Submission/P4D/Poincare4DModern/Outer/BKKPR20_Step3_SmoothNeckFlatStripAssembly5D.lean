import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckAmbientTransfer5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Assemble smooth double tube data using end-strip cap matching. Both
local-injectivity certificates and all four overlaps follow from the
source formulas, regularity, and matching on the flat strips. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold RealInnerProductSpace

def neckFlatLower (ε : ℝ) (u v : Euc 2) : Euc4 :=
  euc2ProdToEuc4 (u, WithLp.toLp 2 ![ε*v 0,-1+ε*v 1])

def neckFlatUpper (ε : ℝ) (u v : Euc 2) : Euc4 :=
  euc2ProdToEuc4 (u, WithLp.toLp 2 ![ε*v 0,1-ε*v 1])

/-- Construction from two regular ambient neck maps whose end strips agree
with the specified cap framings. The overlaps are derived, not assumed. -/
def SmoothDoubleTubeNeckData.ofFlatStrips
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} (L G : AnnularCInfFramedSphere M K)
    (v₁ v₂ : Euc 2) (r₀ : ℝ) (hr₀ : 0<r₀) (hb₁ : ‖v₁‖+r₀≤1) (hb₂ : ‖v₂‖+r₀≤1)
    {ε₁ ε₂ : ℝ} (he₁ : 0<ε₁) (he₂ : 0<ε₂) (he₁le : ε₁≤1/16) (he₂le : ε₂≤1/16)
    (hreg₁ : ∀ p : SphereS2 × ClosedD2, |p.1.1 2 - 1/2|≤1/8 →
      Function.Bijective (fderiv ℝ (fun z : Euc4 => neckModelMapZ (1/2) ε₁
        (sphereLocalParam4D p.1 (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4 (sphereLocalCoord4D p.1,p.2.1))))
    (hreg₂ : ∀ p : SphereS2 × ClosedD2, |p.1.1 2 + 1/2|≤1/8 →
      Function.Bijective (fderiv ℝ (fun z : Euc4 => neckModelMapZ (-1/2) ε₂
        (sphereLocalParam4D p.1 (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4 (sphereLocalCoord4D p.1,p.2.1))))
    (ψ₁ ψ₂ : Euc4 → M)
    (hsm₁ : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ ψ₁)
    (hsm₂ : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ ψ₂)
    (hK₁ : ∀ p : SphereS2 × ClosedD2, |p.1.1 2 - 1/2| ≤ 1/8 →
      ψ₁ (neckModelMapZ (1/2) ε₁ (p.1.1,p.2.1)) ∉ K)
    (hK₂ : ∀ p : SphereS2 × ClosedD2, |p.1.1 2 + 1/2| ≤ 1/8 →
      ψ₂ (neckModelMapZ (-1/2) ε₂ (p.1.1,p.2.1)) ∉ K)
    (hbij₁ : ∀ p : SphereS2 × ClosedD2, |p.1.1 2 - 1/2| ≤ 1/8 →
      let x := neckModelMapZ (1/2) ε₁ (p.1.1,p.2.1)
      Function.Bijective (fderiv ℝ (chartAt Euc4 (ψ₁ x) ∘ ψ₁) x))
    (hbij₂ : ∀ p : SphereS2 × ClosedD2, |p.1.1 2 + 1/2| ≤ 1/8 →
      let x := neckModelMapZ (-1/2) ε₂ (p.1.1,p.2.1)
      Function.Bijective (fderiv ℝ (chartAt Euc4 (ψ₂ x) ∘ ψ₂) x))
    (hlo₁ : ∀ (u v : Euc 2), ‖u‖≤5/2 → ‖v‖≤3/2 →
      ψ₁ (neckFlatLower ε₁ u v) =
        (G.shiftFrame v₁ r₀ hr₀ hb₁).extMap (smoothSouthCapDisk u,v))
    (hhi₁ : ∀ (u v : Euc 2), ‖u‖≤5/2 → ‖v‖≤3/2 →
      ψ₁ (neckFlatUpper ε₁ u v) = L.extMap (smoothNorthCapDiskL u,v))
    (hlo₂ : ∀ (u v : Euc 2), ‖u‖≤5/2 → ‖v‖≤3/2 →
      ψ₂ (neckFlatLower ε₂ u v) = L.extMap (smoothSouthCapDiskL u,v))
    (hhi₂ : ∀ (u v : Euc 2), ‖u‖≤5/2 → ‖v‖≤3/2 →
      ψ₂ (neckFlatUpper ε₂ u v) =
        (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.extMap
          (reflectZEuc3CLE (smoothSouthCapDisk u),v)) :
    SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂ := by
  have hLat₁ (p : SphereS2 × ClosedD2) (hp : |p.1.1 2-1/2|≤1/8) :
      |p.1.1 2|<1 := abs_lt.mpr ⟨by linarith [(abs_le.mp hp).1],by linarith [(abs_le.mp hp).2]⟩
  have hLat₂ (p : SphereS2 × ClosedD2) (hp : |p.1.1 2+1/2|≤1/8) :
      |p.1.1 2|<1 := abs_lt.mpr ⟨by linarith [(abs_le.mp hp).1],by linarith [(abs_le.mp hp).2]⟩
  have hB₁ (p : SphereS2 × ClosedD2) (hp : |p.1.1 2-1/2|≤1/8) :=
    neckModelMapZ_manifold_bij hsm₁ (1/2) ε₁ p (hLat₁ p hp) (hreg₁ p hp) (hbij₁ p hp)
  have hB₂ (p : SphereS2 × ClosedD2) (hp : |p.1.1 2+1/2|≤1/8) :=
    neckModelMapZ_manifold_bij hsm₂ (-1/2) ε₂ p (hLat₂ p hp) (hreg₂ p hp) (hbij₂ p hp)
  refine {
    ε₁:=ε₁,hε₁_pos:=he₁,hε₁_le:=he₁le.trans (by norm_num),
    ε₂:=ε₂,hε₂_pos:=he₂,hε₂_le:=he₂le.trans (by norm_num),
    ψ₁:=ψ₁,contMDiff_ψ₁:=hsm₁,
    ψ₂:=ψ₂,contMDiff_ψ₂:=hsm₂,
    neck₁_disj_K:=hK₁,neck₂_disj_K:=hK₂,
    neck₁_bij:=hB₁,neck₂_bij:=hB₂,
    neck₁_loc_inj:= fun p hp => neckModelMapZ_manifold_local_inj hsm₁ (1/2) ε₁ p (hLat₁ p hp) (hB₁ p hp),
    neck₂_loc_inj:= fun p hp => neckModelMapZ_manifold_local_inj hsm₂ (-1/2) ε₂ p (hLat₂ p hp) (hB₂ p hp),
    agree_north_top:=?_,agree_north_bot:=?_,agree_south_top:=?_,agree_south_bot:=?_,
    cap_gPos:=?_,cap_L_north:=?_,cap_L_south:=?_,cap_gNeg:=?_
  }
  · intro p hw hlow hhigh hv
    let w : SphereS2 := ⟨p.1,hw⟩
    have hs : 1/8<2*(p.1 2-1/2) := by linarith
    have hb : |w.1 2-(1/2)|≤9/64 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hm := neckModelMapZ_blendCylinder (c:=1/2) (Or.inl rfl) he₁ he₁le w p.2 hb hv.le
    have hh := neckModelMapZ_flat_lower (ε:=ε₁) p.1 p.2 hs
    have hu : ‖neckSourceHorizontal (1/2) p.1‖≤5/2 := by
      have ht := hm.2.1
      change ‖(euc4ToEuc2Prod (neckModelMapZ (1/2) ε₁ (p.1,p.2))).1‖<5/2 at ht
      rw [hh,euc4ToEuc2Prod_euc2ProdToEuc4] at ht
      exact ht.le
    rw [hh]
    change _=ψ₁ (neckFlatLower ε₁ (neckSourceHorizontal (1/2) p.1) p.2)
    rw [hlo₁ _ _ hu hv.le]
    rw [show smoothSouthCapDisk (neckSourceHorizontal (1/2) p.1)=doubleCapNorth p.1 from
      smoothSouthCapDisk_eq_doubleCapNorth (w:=w) hlow.le (by linarith)]
  · intro p hw hlow hhigh hv
    let w : SphereS2 := ⟨p.1,hw⟩
    have hs : 2*(p.1 2-1/2)< -1/8 := by linarith
    have hb : |w.1 2-(1/2)|≤9/64 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hm := neckModelMapZ_blendCylinder (c:=1/2) (Or.inl rfl) he₁ he₁le w p.2 hb hv.le
    have hh := neckModelMapZ_flat_upper (ε:=ε₁) p.1 p.2 hs
    have hu : ‖neckSourceHorizontal (1/2) p.1‖≤5/2 := by
      have ht := hm.2.1
      change ‖(euc4ToEuc2Prod (neckModelMapZ (1/2) ε₁ (p.1,p.2))).1‖<5/2 at ht
      rw [hh,euc4ToEuc2Prod_euc2ProdToEuc4] at ht
      exact ht.le
    rw [hh]
    change _=ψ₁ (neckFlatUpper ε₁ (neckSourceHorizontal (1/2) p.1) p.2)
    rw [hhi₁ _ _ hu hv.le]
    rw [show smoothNorthCapDiskL (neckSourceHorizontal (1/2) p.1)=doubleBeltMid p.1 from
      smoothNorthCapDiskL_eq_doubleBeltMid (w:=w) (by linarith) hhigh.le]
  · intro p hw hlow hhigh hv
    let w : SphereS2 := ⟨p.1,hw⟩
    have hs : 1/8<2*(p.1 2-(-1/2)) := by linarith
    have hb : |w.1 2-(-1/2)|≤9/64 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hm := neckModelMapZ_blendCylinder (c:=-1/2) (Or.inr rfl) he₂ he₂le w p.2 hb hv.le
    have hh := neckModelMapZ_flat_lower (ε:=ε₂) p.1 p.2 hs
    have hu : ‖neckSourceHorizontal (-1/2) p.1‖≤5/2 := by
      have ht := hm.2.1
      change ‖(euc4ToEuc2Prod (neckModelMapZ (-1/2) ε₂ (p.1,p.2))).1‖<5/2 at ht
      rw [hh,euc4ToEuc2Prod_euc2ProdToEuc4] at ht
      exact ht.le
    rw [hh]
    change _=ψ₂ (neckFlatLower ε₂ (neckSourceHorizontal (-1/2) p.1) p.2)
    rw [hlo₂ _ _ hu hv.le]
    rw [show smoothSouthCapDiskL (neckSourceHorizontal (-1/2) p.1)=doubleBeltMid p.1 from
      by simpa [neckSourceHorizontal,show (-1 / 2:ℝ)= -(1/2) by ring,w,sub_neg_eq_add] using
        (smoothSouthCapDiskL_eq_doubleBeltMid (w:=w) hlow.le (by linarith))]
  · intro p hw hlow hhigh hv
    let w : SphereS2 := ⟨p.1,hw⟩
    have hs : 2*(p.1 2-(-1/2))< -1/8 := by linarith
    have hb : |w.1 2-(-1/2)|≤9/64 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hm := neckModelMapZ_blendCylinder (c:=-1/2) (Or.inr rfl) he₂ he₂le w p.2 hb hv.le
    have hh := neckModelMapZ_flat_upper (ε:=ε₂) p.1 p.2 hs
    have hu : ‖neckSourceHorizontal (-1/2) p.1‖≤5/2 := by
      have ht := hm.2.1
      change ‖(euc4ToEuc2Prod (neckModelMapZ (-1/2) ε₂ (p.1,p.2))).1‖<5/2 at ht
      rw [hh,euc4ToEuc2Prod_euc2ProdToEuc4] at ht
      exact ht.le
    rw [hh]
    change _=ψ₂ (neckFlatUpper ε₂ (neckSourceHorizontal (-1/2) p.1) p.2)
    rw [hhi₂ _ _ hu hv.le]
    rw [show reflectZEuc3CLE (smoothSouthCapDisk (neckSourceHorizontal (-1/2) p.1))=doubleCapSouth p.1 from
      by simpa [neckSourceHorizontal,show (-1 / 2:ℝ)= -(1/2) by ring,w,sub_neg_eq_add] using
        (reflectZ_smoothSouthCapDisk_eq_doubleCapSouth (w:=w) (by linarith) hhigh.le)]
  · intro w
    have hh := hlo₁ w.1 0 ((mem_closedBall_zero_iff.mp w.2).trans (by norm_num)) (by simp;norm_num)
    rw [show neckFlatLower ε₁ w.1 0 = (WithLp.toLp 2 ![w.1 0,w.1 1,0,(-1:ℝ)] : Euc4) by
      ext i;fin_cases i <;> simp [neckFlatLower,euc2ProdToEuc4]] at hh
    change _ = (G.shiftFrame v₁ r₀ hr₀ hb₁).framing
      (⟨smoothSouthCapDisk w.1,smoothSouthCapDisk_mem_sphere_closedD2 w⟩,⟨0,mem_closedBall_self zero_le_one⟩)
    exact hh.trans ((G.shiftFrame v₁ r₀ hr₀ hb₁).extMap_eq ⟨smoothSouthCapDisk w.1,smoothSouthCapDisk_mem_sphere_closedD2 w⟩ ⟨0,mem_closedBall_self zero_le_one⟩)
  · intro w
    have hh := hhi₁ w.1 0 ((mem_closedBall_zero_iff.mp w.2).trans (by norm_num)) (by simp;norm_num)
    rw [show neckFlatUpper ε₁ w.1 0 = (WithLp.toLp 2 ![w.1 0,w.1 1,0,(1:ℝ)] : Euc4) by
      ext i;fin_cases i <;> simp [neckFlatUpper,euc2ProdToEuc4]] at hh
    change _ = L.framing
      (⟨smoothNorthCapDiskL w.1,smoothNorthCapDiskL_mem_sphere_closedD2 w⟩,⟨0,mem_closedBall_self zero_le_one⟩)
    exact hh.trans (L.extMap_eq ⟨smoothNorthCapDiskL w.1,smoothNorthCapDiskL_mem_sphere_closedD2 w⟩ ⟨0,mem_closedBall_self zero_le_one⟩)
  · intro w
    have hh := hlo₂ w.1 0 ((mem_closedBall_zero_iff.mp w.2).trans (by norm_num)) (by simp;norm_num)
    rw [show neckFlatLower ε₂ w.1 0 = (WithLp.toLp 2 ![w.1 0,w.1 1,0,(-1:ℝ)] : Euc4) by
      ext i;fin_cases i <;> simp [neckFlatLower,euc2ProdToEuc4]] at hh
    change _ = L.framing
      (⟨smoothSouthCapDiskL w.1,smoothSouthCapDiskL_mem_sphere_closedD2 w⟩,⟨0,mem_closedBall_self zero_le_one⟩)
    exact hh.trans (L.extMap_eq ⟨smoothSouthCapDiskL w.1,smoothSouthCapDiskL_mem_sphere_closedD2 w⟩ ⟨0,mem_closedBall_self zero_le_one⟩)
  · intro w
    have hh := hhi₂ w.1 0 ((mem_closedBall_zero_iff.mp w.2).trans (by norm_num)) (by simp;norm_num)
    rw [show neckFlatUpper ε₂ w.1 0 = (WithLp.toLp 2 ![w.1 0,w.1 1,0,(1:ℝ)] : Euc4) by
      ext i;fin_cases i <;> simp [neckFlatUpper,euc2ProdToEuc4]] at hh
    change _ = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.framing
      (⟨reflectZEuc3CLE (smoothSouthCapDisk w.1),(reflectZSphereS2 ⟨smoothSouthCapDisk w.1,smoothSouthCapDisk_mem_sphere_closedD2 w⟩).2⟩,⟨0,mem_closedBall_self zero_le_one⟩)
    exact hh.trans ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.extMap_eq
      ⟨reflectZEuc3CLE (smoothSouthCapDisk w.1),(reflectZSphereS2 ⟨smoothSouthCapDisk w.1,smoothSouthCapDisk_mem_sphere_closedD2 w⟩).2⟩ ⟨0,mem_closedBall_self zero_le_one⟩)

#print axioms SmoothDoubleTubeNeckData.ofFlatStrips
end Poincare4DModern.Outer
