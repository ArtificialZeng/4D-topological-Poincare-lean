import WhiteheadPLCutPrism
import WhiteheadCompressionAtMark

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualFrontier
open ActualDesignDatum
open ActualDesignDatum.WhiteheadPLCut
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)

/-- This uses the original common outer mark in the same physical unary shell.
The relative bicollar supplier remains an explicit input. -/
theorem adjacentSignedShellOuterMark_pi1_injective_of_compression_bicollars
    (h252 : BoundaryLoop252) (T : LevelTree) (b : End T) (n : ℕ)
    (hn : T.kinkCount n (b.val n) = 1) (hn' : T.kinkCount (n+1) (b.val (n+1)) = 1)
    (P : WhiteheadExteriorTriangulation (xor (signedBranchPortSign T b (n+1)) true))
    (hc : CompressionBicollarSupplier (xor (signedBranchPortSign T b (n+1)) true) P) :
    Function.Injective (FundamentalGroup.map (adjacentSignedShellOuterMark T b n hn) innerPeripheralBase) := by
  by_contra h
  obtain ⟨d,hd⟩ := adjacentSignedShellOuterMark_compression h252 T b n hn hn' P h
  obtain ⟨c⟩ := hc d hd
  exact actualOuterCompression_bicollar_contradiction hd c

theorem adjacentSignedShellOuterMark_pi1_injective_of_relative_PL_prisms
    (h252 : BoundaryLoop252) (T : LevelTree) (b : End T) (n : ℕ)
    (hn : T.kinkCount n (b.val n) = 1) (hn' : T.kinkCount (n+1) (b.val (n+1)) = 1)
    (P : WhiteheadExteriorTriangulation (xor (signedBranchPortSign T b (n+1)) true))
    (hp : CompressionPrismSupplier (xor (signedBranchPortSign T b (n+1)) true) P) :
    Function.Injective (FundamentalGroup.map (adjacentSignedShellOuterMark T b n hn) innerPeripheralBase) :=
  adjacentSignedShellOuterMark_pi1_injective_of_compression_bicollars h252 T b n hn hn' P
    (compressionBicollarSupplier_of_prisms P hp)

end Poincare4D.ActualFrontier
