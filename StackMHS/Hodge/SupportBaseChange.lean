module

public import StackMHS.Hodge.OpenPush

/-!
# Proper pullback commutes with extension by zero

For a Cartesian square with horizontal open immersions and vertical
proper maps, the two composites on compactly supported cohomology agree.
Only a set-theoretic preimage condition and commutativity are needed in
the proof. The graph closure gives a common choice of compatible pairs.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace StackMHS

variable {S : Scheme.{0}} {U V X Y : SFT S}

namespace Compactification.Extension

variable {A : Compactification X} {B : Compactification Y}
    {f : X ⟶ Y} [IsProper f.hom] (l : Extension A B f)
    (u : U ⟶ X) (v : V ⟶ Y)

theorem preimage_smaller (h : f.hom ⁻¹' Set.range v.hom ⊆ Set.range u.hom) :
    l.map.hom ⁻¹' Set.range (v ≫ B.j).hom ⊆ Set.range (u ≫ A.j).hom := by
  rintro x ⟨y, hy⟩
  have hx : x ∈ l.map.hom ⁻¹' Set.range B.j.hom := ⟨v.hom y, hy⟩
  rw [l.preimage_open] at hx
  obtain ⟨a, rfl⟩ := hx
  have he : B.j.hom (v.hom y) = B.j.hom (f.hom a) :=
    hy.trans (congrArg (fun k : X ⟶ B.ambient => k.hom a) l.comm)
  obtain ⟨b, hb⟩ := h (show a ∈ f.hom ⁻¹' Set.range v.hom from
    ⟨y, B.j.hom.isOpenEmbedding.injective he⟩)
  exact ⟨b, congrArg A.j.hom hb⟩

end Compactification.Extension

namespace Betti

open Compactification ProperPair

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) (i : ℤ)
    {U V X Y : SchFT K} [Nonempty (Compactification U)] [Nonempty (Compactification V)]
    [Nonempty (Compactification X)] [Nonempty (Compactification Y)]
    (u : U ⟶ X) (v : V ⟶ Y) (g : U ⟶ V) (f : X ⟶ Y)
    [IsOpenImmersion u.hom] [IsOpenImmersion v.hom] [IsProper g.hom] [IsProper f.hom]

theorem openPush_properPull_of_subset (w : u ≫ f = g ≫ v)
    (h : f.hom ⁻¹' Set.range v.hom ⊆ Set.range u.hom) :
    openPush s i v ≫ properPull s i f = properPull s i g ≫ openPush s i u := by
  let B := Classical.arbitrary (Compactification Y)
  let A₀ := Classical.arbitrary (Compactification X)
  let A := graphClosure A₀ B f
  let l : Extension A B f := graphSecond A₀ B f
  let a := openMap A.j (fromOpen B.j) l.map l.preimage_open.le
  let b := openMap (u ≫ A.j) (fromOpen (v ≫ B.j)) l.map (l.preimage_smaller u v h)
  have e : a ≫ restriction v B.j = restriction u A.j ≫ b := by
    apply arrow_ext (M := fromOpen A.j) (N := fromOpen (v ≫ B.j))
    exact (Category.comp_id l.map).trans (Category.id_comp l.map).symm
  have eq := congrArg (fun k : (fromOpen A.j).arrow ⟶ (fromOpen (v ≫ B.j)).arrow =>
    induced s i k) e
  have eb : (u ≫ A.j) ≫ l.map = g ≫ v ≫ B.j := by
    rw [Category.assoc, l.comm, ← Category.assoc, w, Category.assoc]
  rw [induced_comp, induced_comp, induced_proper s i f a l.comm, induced_proper s i g b eb,
    ← openPush_eq s i v (represents_restriction v B.j),
    ← openPush_eq s i u (represents_restriction u A.j)] at eq
  exact eq

/-- Proper base change for the extension by zero of an open subscheme. -/
theorem openPush_properPull (h : IsPullback u.hom g.hom f.hom v.hom) :
    openPush s i v ≫ properPull s i f = properPull s i g ≫ openPush s i u := by
  apply openPush_properPull_of_subset s i u v g f (SFT.Hom.ext h.w)
  rw [← Scheme.Pullback.range_fst, ← h.isoPullback_hom_fst,
    Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr h.isoPullback.hom.surjective, Set.image_univ]

end Betti
end StackMHS
