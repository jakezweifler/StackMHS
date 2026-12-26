module

public import StackMHS.Descent.GroupoidFactor

/-!
# Conjugation and natural isomorphisms of groupoid schemes

An arrow over the objects of a groupoid, starting at the given object
map, transports a morphism of groupoids to one with a new object map by
conjugation. We first transport in each evaluation groupoid, then use the
universal arrow to represent the result by a morphism of schemes.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.Groupoids
open Stacks.Groupoids.GroupoidScheme (EvaluationHom)

universe u

namespace StackMHS.Descent.Groupoid

variable {S : Scheme.{u}} {G H K : GroupoidScheme S} {T : Over S}

/-- The identity of the arrow scheme, regarded as a generalized arrow
from the source to the target. -/
def universal (G : GroupoidScheme S) :
    G.EvaluationHom G.source G.target :=
  ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩

theorem comp_arrow {x y z : G.Evaluation T} (p : x ⟶ y) (q : y ⟶ z) :
    (p ≫ q).arrow = G.compose q.arrow p.arrow (q.source_eq.trans p.target_eq.symm) := rfl

theorem inv_arrow {x y : G.Evaluation T} (p : x ⟶ y) :
    (inv p).arrow = p.arrow ≫ G.inverse := by
  rw [← CategoryTheory.Groupoid.inv_eq_inv]
  rfl

variable (f : GroupoidScheme.Hom G H) (a : G.objects ⟶ H.arrows)

/-- The conjugating arrow at a generalized object. -/
def component (hs : a ≫ H.source = f.mapObjects) (x : G.Evaluation T) :
    (f.evaluation T).obj x ⟶ (x ≫ a ≫ H.target : H.Evaluation T) :=
  ⟨x ≫ a, by rw [Category.assoc, hs]; rfl, Category.assoc _ _ _⟩

/-- Objectwise transport of the functor on generalized points. -/
def transported (hs : a ≫ H.source = f.mapObjects) (T : Over S) :
    G.Evaluation T ⥤ H.Evaluation T where
  obj x := x ≫ a ≫ H.target
  map {x y} p := inv (component f a hs x) ≫ (f.evaluation T).map p ≫ component f a hs y
  map_id x := by simp
  map_comp p q := by simp

def componentIso (hs : a ≫ H.source = f.mapObjects) (x : G.Evaluation T) :
    (f.evaluation T).obj x ≅ (x ≫ a ≫ H.target : H.Evaluation T) :=
  asIso (component f a hs x)

def transportIso (hs : a ≫ H.source = f.mapObjects) (T : Over S) :
    f.evaluation T ≅ transported f a hs T :=
  NatIso.ofComponents (componentIso f a hs) (by
    intro x y p
    change (f.evaluation T).map p ≫ component f a hs y =
      component f a hs x ≫ inv (component f a hs x) ≫ (f.evaluation T).map p ≫ component f a hs y
    rw [IsIso.hom_inv_id_assoc])

/-- The transported arrow on the arrow scheme. -/
def conjugateArrows (hs : a ≫ H.source = f.mapObjects) : G.arrows ⟶ H.arrows :=
  ((transported f a hs G.arrows).map (universal G)).arrow

/-- The underlying arrow of a transported morphism of generalized objects. -/
theorem transported_arrow (hs : a ≫ H.source = f.mapObjects)
    {x y : G.Evaluation T} (p : x ⟶ y) :
    ((transported f a hs T).map p).arrow = p.arrow ≫ conjugateArrows f a hs := by
  unfold conjugateArrows
  change (inv (component f a hs x) ≫ (f.evaluation T).map p ≫ component f a hs y).arrow =
    p.arrow ≫ (inv (component f a hs G.source) ≫
      (f.evaluation G.arrows).map (universal G) ≫ component f a hs G.target).arrow
  simp only [comp_arrow, inv_arrow, groupoidCompose_pre]
  apply groupoidCompose_arrow_eq
  · apply groupoidCompose_arrow_eq
    · change y ≫ a = p.arrow ≫ G.target ≫ a
      rw [← Category.assoc, p.target_eq]
    · change p.arrow ≫ f.mapArrows = p.arrow ≫ 𝟙 _ ≫ f.mapArrows
      rw [Category.id_comp]
  · change (x ≫ a) ≫ H.inverse = p.arrow ≫ (G.source ≫ a) ≫ H.inverse
    rw [← Category.assoc, ← Category.assoc, p.source_eq]

/-- Conjugation of a groupoid morphism by an arrow on objects. -/
def conjugate (hs : a ≫ H.source = f.mapObjects) : GroupoidScheme.Hom G H where
  mapObjects := a ≫ H.target
  mapArrows := conjugateArrows f a hs
  map_source := ((transported f a hs G.arrows).map (universal G)).source_eq
  map_target := ((transported f a hs G.arrows).map (universal G)).target_eq
  map_identity := by
    let x : G.Evaluation G.objects := 𝟙 _
    have h := transported_arrow f a hs (𝟙 x)
    rw [CategoryTheory.Functor.map_id] at h
    change (𝟙 G.objects ≫ a ≫ H.target) ≫ H.identity =
      (𝟙 G.objects ≫ G.identity) ≫ conjugateArrows f a hs at h
    simpa only [Category.id_comp] using h
  map_comp T r t w _ := by
    let x : G.Evaluation T := t ≫ G.source
    let y : G.Evaluation T := t ≫ G.target
    let z : G.Evaluation T := r ≫ G.target
    let p : x ⟶ y := ⟨t, rfl, rfl⟩
    let q : y ⟶ z := ⟨r, w, rfl⟩
    have h := transported_arrow f a hs (p ≫ q)
    rw [CategoryTheory.Functor.map_comp, comp_arrow, comp_arrow] at h
    refine h.symm.trans ?_
    exact groupoidCompose_arrow_eq _ _ _ _ _ _ (transported_arrow f a hs q)
      (transported_arrow f a hs p)

theorem conjugate_evaluation (hs : a ≫ H.source = f.mapObjects) (T : Over S) :
    (conjugate f a hs).evaluation T = transported f a hs T := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y p
  exact evalHom_eq _ _ rfl rfl (transported_arrow f a hs p).symm

/-- Full faithfulness on test schemes is unchanged by conjugation. -/
def conjugateFullyFaithful (hs : a ≫ H.source = f.mapObjects)
    (hf : ∀ T, (f.evaluation T).FullyFaithful) (T : Over S) :
    ((conjugate f a hs).evaluation T).FullyFaithful := by
  rw [conjugate_evaluation]
  exact (hf T).ofIso (transportIso f a hs T)


end StackMHS.Descent.Groupoid
