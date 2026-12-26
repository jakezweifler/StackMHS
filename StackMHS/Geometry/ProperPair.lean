module

public import StackMHS.Geometry.Closure

/-!
# Proper pairs presenting an open subscheme

Allow arbitrary proper ambients, including components disjoint from the
open, and arbitrary scheme structures on the closed complement. Taking
the scheme-theoretic closure gives a dense compactification mapping to
the pair by proper excision. Extensions of morphisms on the open parts
induce extensions on these dense compactifications.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData

namespace StackMHS

variable {S : Scheme.{0}} {U V W : SFT S}

/-- An open part and a closed complement inside a proper scheme. -/
structure ProperPair (U : SFT S) where
  ambient : SFT S
  [proper : IsProper ambient.π]
  j : U ⟶ ambient
  [isOpen : IsOpenImmersion j.hom]
  boundary : SFT S
  inclusion : boundary ⟶ ambient
  [isClosed : IsClosedImmersion inclusion.hom]
  complement : Set.range inclusion.hom = (Set.range j.hom)ᶜ

def Compactification.pair (A : Compactification U) : ProperPair U where
  ambient := A.ambient
  j := A.j
  boundary := A.boundary
  inclusion := A.inclusion
  complement := A.range_inclusion

namespace ProperPair

attribute [instance] ProperPair.proper ProperPair.isOpen ProperPair.isClosed

open Compactification

variable (M : ProperPair U) (N : ProperPair V)

abbrev arrow := Arrow.mk M.inclusion

/-- Forget components disjoint from the open and take the reduced boundary. -/
def dense : Compactification U := close M.j

def embedding : M.dense.ambient ⟶ M.ambient := embed M.j

instance : IsClosedImmersion M.embedding.hom :=
  (inferInstance : IsClosedImmersion (embed M.j).hom)

@[simp, reassoc] theorem dense_embedding : M.dense.j ≫ M.embedding = M.j := close_embed _

theorem preimage : M.embedding.hom ⁻¹' Set.range M.inclusion.hom =
    Set.range M.dense.inclusion.hom :=
  preimage_complement M.j M.inclusion M.complement

theorem excision : IsProperExcision M.inclusion.hom M.embedding.hom :=
  closed_excision M.j M.inclusion M.complement

def denseMap : M.dense.pair.arrow ⟶ M.arrow :=
  Arrow.homMk (f := Arrow.mk M.dense.inclusion) (g := M.arrow)
    (boundaryLift M.dense M.embedding M.inclusion M.preimage.symm.le)
    M.embedding (boundaryLift_fac M.dense M.embedding M.inclusion M.preimage.symm.le)

@[simp] theorem denseMap_right : M.denseMap.right = M.embedding := rfl

/-- An arrow of pairs with fixed ambient map is unique. -/
theorem arrow_ext {M : ProperPair U} {N : ProperPair V}
    {a b : M.arrow ⟶ N.arrow} (e : a.right = b.right) : a = b := by
  ext1
  · apply SFT.Hom.ext
    apply (cancel_mono N.inclusion.hom).mp
    rw [← SFT.comp_hom, ← SFT.comp_hom]
    have ha := Arrow.w a
    rw [e] at ha
    exact congrArg SFT.Hom.hom (ha.trans (Arrow.w b).symm)
  · exact e

variable {M : ProperPair U} {N : ProperPair V}
    (g : U ⟶ V) (a : M.ambient ⟶ N.ambient) (e : M.j ≫ a = g ≫ N.j)

include e in
theorem le_dense_ker :
    N.embedding.hom.ker ≤ (M.embedding.hom ≫ a.hom).ker := by
  have h : M.dense.j.hom ≫ M.embedding.hom ≫ a.hom = g.hom ≫ N.j.hom := by
    rw [← SFT.comp_hom, ← SFT.comp_hom, M.dense_embedding_assoc, e, SFT.comp_hom]
  have d : (M.dense.j.hom ≫ M.embedding.hom ≫ a.hom).ker =
      (M.embedding.hom ≫ a.hom).ker := by
    rw [Scheme.Hom.ker_comp, M.dense.j.hom.ker_eq_bot, map_bot]
  rw [← d, h]
  change N.j.hom.imageι.ker ≤ _
  rw [show N.j.hom.imageι.ker = N.j.hom.ker from N.j.hom.ker.ker_subschemeι]
  exact g.hom.le_ker_comp _

def denseLift : M.dense.ambient ⟶ N.dense.ambient :=
  ⟨IsClosedImmersion.lift _ _ (le_dense_ker g a e), by
    rw [← N.embedding.over, ← Category.assoc, IsClosedImmersion.lift_fac,
      Category.assoc, a.over, M.embedding.over]⟩

private theorem denseLift_embedding : denseLift g a e ≫ N.embedding = M.embedding ≫ a :=
  SFT.Hom.ext (IsClosedImmersion.lift_fac _ _ _)

/-- Factor an extension through the dense models. -/
def restrict : Extension M.dense N.dense g where
  map := denseLift g a e
  comm := by
    apply SFT.Hom.ext
    apply (cancel_mono N.embedding.hom).mp
    rw [← SFT.comp_hom, ← SFT.comp_hom, Category.assoc, Category.assoc,
      N.dense_embedding, denseLift_embedding, M.dense_embedding_assoc, e]

@[reassoc (attr := simp)] theorem restrict_embedding :
    (restrict g a e).map ≫ N.embedding = M.embedding ≫ a :=
  denseLift_embedding g a e

theorem restrict_pair [IsProper g.hom] (f : M.arrow ⟶ N.arrow) (hf : f.right = a) :
    (restrict g a e).pair ≫ N.denseMap = M.denseMap ≫ f := by
  apply arrow_ext (M := M.dense.pair) (N := N)
  exact (restrict_embedding g a e).trans (congrArg (M.embedding ≫ ·) hf.symm)

end ProperPair
end StackMHS
