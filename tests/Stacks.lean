import StackMHS
import StacksFrontier.AlgebraicGeometry.Stacks.DeligneMumfordStack

open AlgebraicGeometry CategoryTheory

#check Scheme
#check Scheme.pt
#check Scheme.Hom.pt
#check Sp.ptEquiv
#check SFT
#check SFT.forget
#check SchFT
#check IsSFT
#check BigFppfOver
#check BigFppfOver.toScheme
#check Stack.IsDeligneMumfordStack
#check Stack.IsDeligneMumfordStackUniv
#check siteObject
#check ObjectProperty.hom_ext
#print axioms Sp.ptEquiv
#print axioms SFT.forget
#print axioms IsSFT.of_comp
#print axioms SFT.isIso_of_hom
#print axioms SFT.pt_comp

universe u
variable {B : BigFppfSite.{u}} {S : Scheme.{u}} (hS : B.Contains S)

example (A : SFT S) (hA : B.Contains A.X) : BigFppfOver B S hS :=
  siteObject B S hS hA A.π

example (A : SFT S) (hA : B.Contains A.X) :
    (BigFppfOver.toScheme B S hS).obj (siteObject B S hS hA A.π) = (SFT.forget S).obj A := rfl

example (U : BigFppfOver B S hS) [IsSFT U.hom.hom] : SFT S :=
  ⟨U.left.obj, U.hom.hom⟩

example {A D : SFT S} (hA : B.Contains A.X) (hD : B.Contains D.X) (f : A ⟶ D) :
    siteObject B S hS hA A.π ⟶ siteObject B S hS hD D.π :=
  Over.homMk (ObjectProperty.homMk f.hom) (by apply ObjectProperty.hom_ext; exact f.over)
