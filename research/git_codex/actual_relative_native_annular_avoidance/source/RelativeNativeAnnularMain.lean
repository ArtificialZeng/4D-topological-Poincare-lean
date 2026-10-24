import RelativeNativeAnnularCore
import NativeBandEmbedding

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRelativeNativeAnnularAvoidance

/-- The actual original native embeddings supply both inputs to the relative construction. -/
theorem relativeNativeAnnularTarget_holds : relativeNativeAnnularTarget :=
  relative_of_native_embeddings
    ActualNativeBandEmbeddingProof.nativeBandEmbeddingTarget_holds.1
    ActualNativeBandEmbeddingProof.nativeBandEmbeddingTarget_holds.2

theorem exact_consumer : relativeNativeAnnularTarget := exactRaw relativeNativeAnnularTarget_holds

end Poincare4D.ActualRelativeNativeAnnularAvoidance
