module

public import StackMHS.Weights.SupportedGrade

/-!
# The highest grade of compactly supported cohomology

For a proper pair (X,D) presenting U, grᵂᵢ H_cⁱ(U) is the kernel of the
map from grᵂᵢ Hⁱ(X) to grᵂᵢ Hⁱ(D). When X is smooth projective, the
ungraded kernel on Hⁱ(X) itself is the same object. No hypothesis on
smoothness, reducedness or normal crossings of D is needed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence

namespace StackMHS.Betti

open MHSCat

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ)

section Arrow

variable {D E X Y : SchFT K} (z : D ⟶ X) (z' : E ⟶ Y)

/-- Projection is injective on the ith grade because the preceding
term Hⁱ⁻¹(D) has weights at most i−1. -/
theorem relativeProjection_grWeight_injective [IsProper D.π] :
    Function.Injective ((relativeProjection s i z).grWeightMap i) :=
  MHS.Hom.grWeight_injective_of_exact _ _
    (relative_exact s (i - 1) z (sub_add_cancel i 1)).2.2 (scheme_proper_upper s (i - 1) D)

/-- Kernel formula on grᵂᵢ, valid even with singular ambient scheme. -/
def relativeGrKernelIso [IsProper D.π] :
    (grWeight i).obj (relativeObj s z i) ≅
      of ((schemePull s i z).grWeightHom i).kernel :=
  ((relativeProjection s i z).grWeightHom i).exactKernelIso
    ((schemePull s i z).grWeightHom i) (relativeProjection_grWeight_injective s i z)
    (MHS.Hom.grWeight_exact _ _ (relative_exact s i z rfl).1 i)

@[reassoc]
theorem relativeGrKernelIso_ι [IsProper D.π] :
    (relativeGrKernelIso s i z).hom ≫
      ofHom ((schemePull s i z).grWeightHom i).isSub_ker.inclusion =
      (grWeight i).map (ofHom (relativeProjection s i z)) := by
  apply hom_ext
  exact LinearMap.ext fun _ => rfl

/-- Smoothness of X gives the complementary bound, so the entire kernel
of the ungraded projection is the preceding weight. -/
theorem relativeProjection_ker [IsProper D.π] [Smooth X.π] [IsQuasiProjective X.π] :
    LinearMap.ker (relativeProjection s i z).toLinearMap =
      (schemePair s i z).W (i - 1) :=
  MHS.Hom.ker_eq_weight_of_exact _ _
    (relative_exact s (i - 1) z (sub_add_cancel i 1)).2.2
    (scheme_proper_upper s (i - 1) D) (scheme_smooth_lower s i X _ (by omega))

variable [IsProper D.π] [Smooth X.π] [IsProjective X.π]

/-- If the ambient scheme is smooth projective the target is the
ordinary restriction kernel with its induced Hodge structure. -/
def relativeTopKernelIso :
    (grWeight i).obj (relativeObj s z i) ≅ of (schemePull s i z).kernel := by
  have := IsProjective.isProper X.π
  have := IsProjective.isQuasiProjective X.π
  exact (relativeProjection s i z).topKernelIso (schemePull s i z) i
    (relativeProjection_ker s i z) (schemePair_proper_upper s i z)
    (relative_exact s i z rfl).1

/-- The inclusion of the highest grade into the ambient cohomology. -/
abbrev relativeTopι : (grWeight i).obj (relativeObj s z i) ⟶ of (schemeMHS s i X) :=
  (relativeTopKernelIso s i z).hom ≫ ofHom (schemePull s i z).isSub_ker.inclusion

@[reassoc]
theorem relativeTopι_projection :
    (grWeightπ i).app (relativeObj s z i) ≫ relativeTopι s i z =
      (weightι i).app (relativeObj s z i) ≫ ofHom (relativeProjection s i z) := by
  apply hom_ext
  exact LinearMap.ext fun _ => rfl

/-- The kernel identification commutes with pullback along every
commutative square of pairs, after inclusion in ambient cohomology. -/
@[reassoc]
theorem relativeTopι_natural [IsProper E.π] [Smooth Y.π] [IsProjective Y.π]
    (f : X ⟶ Y) (g : D ⟶ E) (w : g ≫ z' = z ≫ f) :
    (grWeight i).map (ofHom (relativePull s i z z' f g w)) ≫ relativeTopι s i z =
      relativeTopι s i z' ≫ ofHom (schemePull s i f) :=
  topGrade_natural _ _ _ _ (relativeProjection_natural s i z z' f g w)
    _ _ (relativeTopι_projection s i z') (relativeTopι_projection s i z)

end Arrow

section Supports

variable {U V : SchFT K} [Nonempty (Compactification U)] [Nonempty (Compactification V)]
    (A : ProperPair U) (B : ProperPair V)

/-- Any proper compactified pair computes the highest grade, as the
kernel of the map between the corresponding highest grades. -/
def compactSupportGrKernelIso :
    (grWeight i).obj (compactSupport s i U) ≅
      of ((schemePull s i A.inclusion).grWeightHom i).kernel := by
  have : IsProper A.boundary.π := by
    rw [← A.inclusion.over]
    infer_instance
  exact (grWeight i).mapIso (A.supportIso s i) ≪≫ relativeGrKernelIso s i A.inclusion

variable [Smooth A.ambient.π] [IsProjective A.ambient.π]

/-- The highest weight grade of H_cⁱ(U) is the kernel of restriction
from a smooth projective ambient scheme to its closed boundary. -/
def compactSupportTopKernelIso :
    (grWeight i).obj (compactSupport s i U) ≅ of (schemePull s i A.inclusion).kernel := by
  have : IsProper A.boundary.π := by
    rw [← A.inclusion.over]
    infer_instance
  exact (grWeight i).mapIso (A.supportIso s i) ≪≫ relativeTopKernelIso s i A.inclusion

def compactSupportTopι : (grWeight i).obj (compactSupport s i U) ⟶
    of (schemeMHS s i A.ambient) := by
  have : IsProper A.boundary.π := by rw [← A.inclusion.over]; infer_instance
  exact (grWeight i).map (A.supportIso s i).hom ≫ relativeTopι s i A.inclusion

@[reassoc]
theorem compactSupportTopKernelIso_ι :
    (compactSupportTopKernelIso s i A).hom ≫ ofHom (schemePull s i A.inclusion).isSub_ker.inclusion =
      compactSupportTopι s i A := Category.assoc _ _ _

/-- The map obtained from a proper morphism extending to the models
is the usual pullback on the ambient groups restricted to the kernels. -/
@[reassoc]
theorem compactSupportTopι_natural [Smooth B.ambient.π] [IsProjective B.ambient.π]
    (g : U ⟶ V) [IsProper g.hom] (f : A.arrow ⟶ B.arrow)
    (e : A.j ≫ f.right = g ≫ B.j) :
    (grWeight i).map (properPull s i g) ≫ compactSupportTopι s i A =
      compactSupportTopι s i B ≫ ofHom (schemePull s i f.right) := by
  have : IsProper A.boundary.π := by rw [← A.inclusion.over]; infer_instance
  have : IsProper B.boundary.π := by rw [← B.inclusion.over]; infer_instance
  dsimp only [compactSupportTopι]
  erw [Category.assoc, ← Category.assoc ((grWeight i).map (properPull s i g)), ← Functor.map_comp,
    ProperPair.supportIso_natural s i g f e, Functor.map_comp, Category.assoc]
  exact congrArg ((grWeight i).map (B.supportIso s i).hom ≫ ·)
    (relativeTopι_natural s i A.inclusion B.inclusion f.right f.left f.w)

end Supports
end StackMHS.Betti
