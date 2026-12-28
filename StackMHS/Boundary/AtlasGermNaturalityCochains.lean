module

public import StackMHS.Boundary.AtlasGermNaturalityGeometry
public import StackMHS.Duality.GermSchemeProduct
public import StackMHS.Geometry.PD.CompactPair

/-!
# Pullback of invariant cochains to an étale test pair

Compatibility with cup products is checked on the Čech cover of the
open part. The test maps are arbitrary morphisms of simplicial diagrams
over the given ambient nerve map.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Stacks.Groupoids Set
open OAI.NumberTheory.Transcendence
open StackMHS.Betti.GermSum StackMHS.Betti.GermSum.Naturality StackMHS.Descent.Groupoid
open scoped Simplicial

namespace StackMHS.Boundary.NCAtlas.GermTest

local notation "s" => RingHom.id ℂ
local notation "b" => Sp.pt s

variable {V Y B W : SchFT ℂ} (p : V ⟶ Y) [Etale p.hom] [Surjective p.hom]
    (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    (a : GroupoidScheme.Hom (Cech.G p) A.groupoid)
    (i : B ⟶ Y) (j : W ⟶ Y) (f : Cech.R (cover p j) ⟶ A.interiorNerve)
    (u : pair p i ⟶ A.pair)
    (hf : f ≫ A.interiorImmersion = sub p j ≫ nerveMap a)
    (hu : u.right = nerveMap a)

attribute [local instance] cover_etale cover_surjective

def ordinary : A.germOrdinary ⟶ₖ cochains (W.pt b) :=
  (Cech.ordinaryPull s (cover p j) f).comp (openRestriction b A.interiorImmersion)

def supported : A.germSupported ⟶ₖ (vanishing (range (i.an b))).cx :=
  (Cech.relativePull s p (cover p i) (pullback.fst p i) i pullback.condition.symm u).comp
    (toRelativeRows b A.pair A.germ_openPart)

include hf in
theorem ordinary_vertex (n : ℤ) (x : (fixedRows b A.ambient).cx.E n) :
    (pull (Naturality.vertex b (Cech.augmented (cover p j)))).f n
      ((ordinary p A j f).f n ((Sections.read _ _ _).f n x)) =
      (pull (atLevel b (sub p j) 0)).f n ((pull (atLevel b (nerveMap a) 0)).f n
        ((Sections.val _ _).f n x)) := by
  have e : (atLevel b A.interiorImmersion 0).comp (atLevel b f 0) =
      (atLevel b (nerveMap a) 0).comp (atLevel b (sub p j) 0) :=
    SFT.an_comm b (congrArg (fun g => g.app (op ⦋0⦌)) hf)
  erw [ordinary, Cx.Hom.comp_f, AddMonoidHom.comp_apply, Cech.ordinaryPull_vertex,
    openRestriction_read, ← pull_comp_apply, e, pull_comp_apply]

include hu in
theorem supported_vertex (n : ℤ) (y : A.germSupported.E n) :
    (pull (Naturality.vertex b (Cech.augmented p))).f n
      ((vanishing _).val ((supported p A i u).f n y)) =
      (pull (atLevel b (nerveMap a) 0)).f n
        ((Sections.forget (drop b A.ambient 0) (tip b A.ambient) _).f n y) := by
  let z := (toRelativeRows b A.pair A.germ_openPart).f n y
  have h := Cech.relativePull_vertex s p (cover p i) (pullback.fst p i) i
    pullback.condition.symm u n z
  rw [hu] at h
  exact h

include hu in
theorem supported_open (n : ℤ) (y : A.germSupported.E n) :
    (pull (Naturality.vertex b (Cech.augmented (cover p j)))).f n ((pull (j.an b)).f n
      ((vanishing _).val ((supported p A i u).f n y))) =
      (pull (atLevel b (sub p j) 0)).f n ((pull (atLevel b (nerveMap a) 0)).f n
        ((Sections.forget (drop b A.ambient 0) (tip b A.ambient) _).f n y)) := by
  erw [← pull_comp_apply, ← cover_comm, pull_comp_apply, supported_vertex p A a i u hu]

include hf hu in
theorem cup {l m n : ℤ} (e : l+m=n) (x : A.germOrdinary.E l) (y : A.germSupported.E m) :
    (pull (j.an b)).f n ((vanishing _).val ((supported p A i u).f n (A.germProduct.f e x y))) =
      (product (W.pt b)).f e ((ordinary p A j f).f l x)
        ((pull (j.an b)).f m ((vanishing _).val ((supported p A i u).f m y))) := by
  apply pull_injective _ (Cech.vertex_localHomeo b (cover p j)) (Cech.vertex_surj b (cover p j))
  obtain ⟨x,rfl⟩ := Sections.read_surjective (drop b A.ambient 0) (tip b A.ambient)
    (openPart b A.interiorImmersion) l x
  let v := (Sections.val (drop b A.ambient 0) (tip b A.ambient)).f l x
  let w := (Sections.forget (drop b A.ambient 0) (tip b A.ambient) (openPart b A.interiorImmersion)).f m y
  let g := atLevel b (nerveMap a) 0
  let k := atLevel b (sub p j) 0
  let r := Naturality.vertex b (Cech.augmented (cover p j))
  refine Eq.trans (supported_open p A a i j u hu n _) ?_
  refine Eq.trans (congrArg ((pull k).f n) (pull_product g e v w)) ?_
  refine Eq.trans (pull_product k e _ _) ?_
  refine Eq.trans ?_ (pull_product r e _ _).symm
  exact congrArg₂ (fun x y => (product (level b (Cech.R (cover p j)) 0)).f e x y)
    (ordinary_vertex p A a j f hf l x).symm (supported_open p A a i j u hu m y).symm

end StackMHS.Boundary.NCAtlas.GermTest
