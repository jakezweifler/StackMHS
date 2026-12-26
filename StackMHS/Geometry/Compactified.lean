/-
The proof of ext_of_dense adapts the equalizer argument from
Mathlib/AlgebraicGeometry/Morphisms/Separated.lean at
6c9a0a07bbbce9b0205b16c83a17b8458f4bcdf9 to scheme-theoretic density.
Copyright (c) 2024 Christian Merten. All rights reserved.
Authors of the original file Christian Merten, Andrew Yang.
Apache License 2.0, see licenses/mathlib-Apache-2.0.txt.
-/
module

public import StackMHS.Betti.Point.SFT
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Compactifications and common refinements

A compactification is an open immersion into a proper scheme over the
base, with schematically dense image. This condition makes comparisons
unique even in the presence of nilpotents. For two compactifications
take the scheme-theoretic image in their fiber product. Both projections
are proper and extend the identity of the open part.

The construction compares existing compactifications. Existence for
a given scheme is a separate question.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace StackMHS

namespace Geometry

/-- The canonical factorization through the scheme-theoretic image
is schematically dominant. -/
theorem dominant_toImage {X Y : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f] :
    IsSchemeTheoreticallyDominant f.toImage := by
  let I := f.toImage.ker
  have hi : (I.subschemeι ≫ f.imageι).ker = f.imageι.ker := by
    change I.map f.imageι = f.imageι.ker
    rw [show I = f.toImage.ker from rfl, Scheme.IdealSheafData.map_ker, f.toImage_imageι]
    exact f.ker.ker_subschemeι.symm
  have h := IsClosedImmersion.isIso_of_ker_eq (I.subschemeι ≫ f.imageι)
    f.imageι I.subschemeι rfl hi
  exact ⟨I.ker_subschemeι.symm.trans (IsClosedImmersion.isIso_iff_ker_eq_bot.mp h)⟩

/-- The equalizer argument of mathlib's
`AlgebraicGeometry.ext_of_isDominant_of_isSeparated` with scheme-theoretic
density, so the source need not be reduced. -/
theorem ext_of_dense {U X Y S : Scheme.{0}} {f g : X ⟶ Y}
    (s : Y ⟶ S) [IsSeparated s] (h : f ≫ s = g ≫ s)
    (j : U ⟶ X) [IsSchemeTheoreticallyDominant j] (e : j ≫ f = j ≫ g) : f = g := by
  let A : Over S := Over.mk (f ≫ s)
  let B : Over S := Over.mk s
  let V : Over S := Over.mk (j ≫ f ≫ s)
  let a : A ⟶ B := Over.homMk f
  let b : A ⟶ B := Over.homMk g h.symm
  let k : V ⟶ A := Over.homMk j
  have : IsSeparated B.hom := ‹IsSeparated s›
  let m := equalizer.ι a b
  let l := equalizer.lift k (show k ≫ a = k ≫ b by ext1; exact e)
  have hl : l.left ≫ m.left = j := by
    rw [← Over.comp_left]
    exact congrArg (fun t : V ⟶ A => t.left) (equalizer.lift_ι k _)
  have hm : IsIso m.left := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr <|
    bot_unique ((l.left.le_ker_comp m.left).trans_eq (by rw [hl, j.ker_eq_bot]))
  rw [← cancel_epi m.left]
  exact congrArg (fun t : equalizer a b ⟶ B => t.left) (equalizer.condition a b)

end Geometry

variable {S : Scheme.{0}}

/-- A proper model with a schematically dense open immersion over S. -/
structure Compactification (U : SFT S) where
  ambient : SFT S
  [proper : IsProper ambient.π]
  j : U ⟶ ambient
  [isOpen : IsOpenImmersion j.hom]
  [dense : IsSchemeTheoreticallyDominant j.hom]

namespace Compactification

attribute [instance] proper isOpen dense

variable {U : SFT S} (A B C : Compactification U)

/-- A morphism of compactifications fixes the given open part. -/
structure Hom where
  map : A.ambient ⟶ B.ambient
  comm : A.j ≫ map = B.j

attribute [reassoc (attr := simp)] Hom.comm

instance : Subsingleton (Hom A B) where
  allEq f g := by
    have e : f.map = g.map := SFT.Hom.ext <| Geometry.ext_of_dense B.ambient.π
      (f.map.over.trans g.map.over.symm) A.j.hom <|
        congrArg (fun k : U ⟶ B.ambient => k.hom) (f.comm.trans g.comm.symm)
    cases f
    cases g
    congr

instance : Category (Compactification U) where
  Hom := Hom
  id X := ⟨𝟙 X.ambient, Category.comp_id _⟩
  comp f g := ⟨f.map ≫ g.map, by rw [← Category.assoc, f.comm, g.comm]⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

instance : Quiver.IsThin (Compactification U) := fun X Y => inferInstanceAs (Subsingleton (Hom X Y))

@[simp] theorem id_map : (𝟙 A : A ⟶ A).map = 𝟙 A.ambient := rfl

@[simp] theorem comp_map {A B C : Compactification U} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).map = f.map ≫ g.map := rfl

instance (f : A ⟶ B) : IsProper f.map.hom := by
  have : IsProper (f.map.hom ≫ B.ambient.π) := f.map.over.symm ▸ A.proper
  exact IsProper.of_comp _ B.ambient.π

section Graph

variable {V : SFT S} (B : Compactification V) (g : U ⟶ V)

/-- An extension over a map on the open parts. Every fixed map has at most
one extension to the given models because the target is separated. -/
structure Extension where
  map : A.ambient ⟶ B.ambient
  comm : A.j ≫ map = g ≫ B.j

attribute [reassoc (attr := simp)] Extension.comm

instance : Subsingleton (Extension A B g) where
  allEq f k := by
    have e : f.map = k.map := SFT.Hom.ext <| Geometry.ext_of_dense B.ambient.π
      (f.map.over.trans k.map.over.symm) A.j.hom <|
        congrArg (fun t : U ⟶ B.ambient => t.hom) (f.comm.trans k.comm.symm)
    cases f
    cases k
    congr

instance (f : Extension A B g) : IsProper f.map.hom := by
  have : IsProper (f.map.hom ≫ B.ambient.π) := f.map.over.symm ▸ A.proper
  exact IsProper.of_comp _ B.ambient.π

/-- Graph map to the fiber product of the ambient schemes. -/
def graph : U.X ⟶ pullback A.ambient.π B.ambient.π :=
  pullback.lift A.j.hom (g ≫ B.j).hom (A.j.over.trans (g ≫ B.j).over.symm)

@[simp, reassoc] theorem graph_fst :
    graph A B g ≫ pullback.fst A.ambient.π B.ambient.π = A.j.hom := pullback.lift_fst ..

@[simp, reassoc] theorem graph_snd :
    graph A B g ≫ pullback.snd A.ambient.π B.ambient.π = (g ≫ B.j).hom := pullback.lift_snd ..

instance : IsImmersion (graph A B g) := by
  have : IsImmersion (graph A B g ≫ pullback.fst _ _) := by rw [graph_fst]; infer_instance
  exact IsImmersion.of_comp _ (pullback.fst A.ambient.π B.ambient.π)

instance : QuasiCompact (graph A B g) := by
  have : QuasiCompact (graph A B g ≫ pullback.fst _ _) := by rw [graph_fst]; infer_instance
  exact QuasiCompact.of_comp _ (pullback.fst A.ambient.π B.ambient.π)

/-- The scheme-theoretic closure of U in the product. -/
def graphClosure : Compactification U := by
  let p := (graph A B g).imageι ≫ pullback.fst A.ambient.π B.ambient.π ≫ A.ambient.π
  have h : IsProper p := by unfold p; infer_instance
  let Y : SFT S := { X := (graph A B g).image, π := p, sft := {} }
  exact { ambient := Y
          proper := h
          j := ⟨(graph A B g).toImage, by
            change (graph A B g).toImage ≫ p = _
            simp [p, ← Category.assoc]⟩
          isOpen := (inferInstance : IsOpenImmersion (graph A B g).toImage)
          dense := Geometry.dominant_toImage (graph A B g) }

def graphFirst : graphClosure A B g ⟶ A where
  map := ⟨(graph A B g).imageι ≫ pullback.fst A.ambient.π B.ambient.π, Category.assoc ..⟩
  comm := SFT.Hom.ext <| by
    change (graph A B g).toImage ≫ (graph A B g).imageι ≫ pullback.fst A.ambient.π B.ambient.π = _
    simp

def graphSecond : Extension (graphClosure A B g) B g where
  map := ⟨(graph A B g).imageι ≫ pullback.snd A.ambient.π B.ambient.π, by
    change _ = (graph A B g).imageι ≫ pullback.fst A.ambient.π B.ambient.π ≫ A.ambient.π
    exact (Category.assoc (graph A B g).imageι (pullback.snd A.ambient.π B.ambient.π)
      B.ambient.π).trans (congrArg ((graph A B g).imageι ≫ ·)
        (pullback.condition (f := A.ambient.π) (g := B.ambient.π)).symm)⟩
  comm := SFT.Hom.ext <| by
    change (graph A B g).toImage ≫ (graph A B g).imageι ≫ pullback.snd A.ambient.π B.ambient.π = _
    simp

end Graph

/-- The special case of the graph of the identity gives a common model. -/
def common := graphClosure A B (𝟙 U)

def first : common A B ⟶ A := graphFirst A B (𝟙 U)

def second : common A B ⟶ B where
  map := (graphSecond A B (𝟙 U)).map
  comm := (graphSecond A B (𝟙 U)).comm.trans (Category.id_comp _)

variable {A B C : Compactification U} {V W : SFT S}

def Hom.extension (f : A ⟶ B) : Extension A B (𝟙 U) :=
  ⟨f.map, f.comm.trans (Category.id_comp _).symm⟩

namespace Extension

variable {D E : Compactification V} {F : Compactification W} {g : U ⟶ V} {k : V ⟶ W}

/-- Refine the source of an extension. -/
def pre (f : A ⟶ B) (l : Extension B D g) : Extension A D g :=
  ⟨f.map ≫ l.map, by rw [← Category.assoc, f.comm, l.comm]⟩

/-- Refine the target comparison after an extension. -/
def post (l : Extension A D g) (f : D ⟶ E) : Extension A E g :=
  ⟨l.map ≫ f.map, by rw [← Category.assoc, l.comm, Category.assoc, f.comm]⟩

def comp (l : Extension A D g) (r : Extension D F k) : Extension A F (g ≫ k) :=
  ⟨l.map ≫ r.map, by rw [← Category.assoc, l.comm, Category.assoc, r.comm, Category.assoc]⟩

end Extension
end Compactification
end StackMHS
