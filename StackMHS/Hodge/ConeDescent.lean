module

public import StackMHS.Hodge.SimplicialFinite

/-!
# Descent for the relative cohomology of a morphism of cells

A finite group quotient with descent at both ends has descent on
the cone. Only the two adjacent degrees are needed. With trivial group
this also gives the comparison theorem for cones of commutative squares.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry OAI.NumberTheory.Transcendence
open StackMHS.Betti

namespace StackMHS.OrbitMap

variable {G : Type} [Group G] {C D : Type*} [Category* C] [Category* D]
    (A B : OrbitMap G C)

/-- A functor carries the invariant arrow to another invariant arrow. -/
def applyFunctor (F : C ⥤ D) : OrbitMap G D where
  total := F.obj A.total
  base := F.obj A.base
  act := (F.mapEnd A.total).comp A.act
  p := F.map A.p
  over g := by
    change F.map (A.act g).asHom ≫ F.map A.p = _
    rw [← F.map_comp, A.over]

variable (f : A.total ⟶ B.total) (b : A.base ⟶ B.base)

/-- The action on an equivariant morphism. -/
def arrowAction (e : ∀ g, (A.act g).asHom ≫ f = f ≫ (B.act g).asHom) :
    G →* End (Arrow.mk f) where
  toFun g := End.of (Arrow.homMk' (A.act g).asHom (B.act g).asHom (e g))
  map_one' := by
    apply End.ext
    apply Arrow.hom_ext
    · exact congrArg End.asHom (map_one A.act)
    · exact congrArg End.asHom (map_one B.act)
  map_mul' g h := by
    apply End.ext
    apply Arrow.hom_ext
    · exact congrArg End.asHom (map_mul A.act g h)
    · exact congrArg End.asHom (map_mul B.act g h)

/-- Two compatible orbit maps give an orbit map in the arrow category. -/
def arrow (e : ∀ g, (A.act g).asHom ≫ f = f ≫ (B.act g).asHom)
    (w : A.p ≫ b = f ≫ B.p) : OrbitMap G (Arrow C) where
  total := Arrow.mk f
  base := Arrow.mk b
  act := arrowAction A B f e
  p := Arrow.homMk' A.p B.p w
  over g := Arrow.hom_ext _ _ (A.over g) (B.over g)

/-- A square for the group with one element. -/
def trivial {X Y : C} (p : X ⟶ Y) : OrbitMap Unit C where
  total := X
  base := Y
  act := 1
  p := p
  over _ := Category.id_comp _

theorem trivial_descends {X Y : C} (p : X ⟶ Y) (F : Cᵒᵖ ⥤ MHSCat.{0}) :
    (trivial p).Descends F ↔ IsIso (F.map p.op) := by
  rw [MHSCat.isIso_iff_bijective]
  constructor
  · intro h
    refine ⟨h.inj, fun x => h.lift x ?_⟩
    rintro ⟨⟩
    change MHSCat.hom (F.map (𝟙 (op X))) x = x
    rw [F.map_id]
    rfl
  · intro h
    exact ⟨h.1, fun x _ => h.2 x⟩

end StackMHS.OrbitMap

namespace StackMHS.Betti.Cone

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) {j : ℤ}

abbrev Pair (K : Type) [Field K] := Arrow (Cell (SchFT K))

/-- The formal mapping cone is functorial for strictly commuting squares. -/
def diagram : Pair K ⥤ Cell (SchFT K) where
  obj X := Cell.cone X.hom
  map f := Cell.coneMap _ _ f.left f.right f.w
  map_id _ := Cell.coneMap_id _ _
  map_comp f g := (Cell.coneMap_comp _ _ _ _ f.w _ _ _ g.w).symm

abbrev cohomology := (diagram (K := K)).op ⋙ cellFunctor s i
abbrev source := (Arrow.leftFunc : Pair K ⥤ Cell (SchFT K)).op ⋙ cellFunctor s i
abbrev target := (Arrow.rightFunc : Pair K ⥤ Cell (SchFT K)).op ⋙ cellFunctor s i

def pullback : target s i ⟶ source s i where
  app X := MHSCat.ofHom (cellPull s i X.unop.hom)
  naturality _ _ f := FiniteDescent.pull_square (cellFunctor s i) f.unop.w.symm

def projection : cohomology s i ⟶ target s i where
  app X := MHSCat.ofHom (cellPull s i (Cell.inCone X.unop.hom))
  naturality _ _ f := FiniteDescent.pull_square (cellFunctor s i)
    (Cell.inCone_coneMap _ _ _ _ f.unop.w)

def connecting (h : i + 1 = j) : source s i ⟶ cohomology s j where
  app X := MHSCat.ofHom (cellDelta s i X.unop.hom h)
  naturality _ _ f := MHSCat.hom_ext (LinearMap.ext
    (Cell.δS_pullS (SFT.anFunctor (Sp.pt s)) ℚ _ _ _ _ f.unop.w h))

/-- A five-lemma argument on the relative long exact sequence. -/
theorem descends {G : Type} [Group G] [Finite G] (A : OrbitMap G (Pair K))
    (t₁ : A.Descends (target s (i-1))) (s₁ : A.Descends (source s (i-1)))
    (t₀ : A.Descends (target s i)) (s₀ : A.Descends (source s i)) :
    A.Descends (cohomology s i) := by
  let e : i - 1 + 1 = i := by omega
  apply OrbitMap.five (pullback s (i-1)) (connecting s (i-1) e)
    (projection s i) (pullback s i)
  · exact fun X => exact_pull_delta s X.hom _ e
  · exact fun X => exact_delta_pull s X.hom _ e
  · exact fun X => exact_pull_pull s X.hom _
  · exact t₁
  · exact s₁
  · exact t₀
  · exact s₀

/-- An isomorphism at both ends in degrees i−1 and i induces one in
degree i on the cones. -/
theorem isIso {X Y : Pair K} (f : X ⟶ Y)
    (t₁ : IsIso ((cellFunctor s (i-1)).map f.right.op))
    (s₁ : IsIso ((cellFunctor s (i-1)).map f.left.op))
    (t₀ : IsIso ((cellFunctor s i).map f.right.op))
    (s₀ : IsIso ((cellFunctor s i).map f.left.op)) :
    IsIso ((cohomology s i).map f.op) :=
  (OrbitMap.trivial_descends f _).mp (descends s i (OrbitMap.trivial f)
    ((OrbitMap.trivial_descends f _).mpr t₁) ((OrbitMap.trivial_descends f _).mpr s₁)
    ((OrbitMap.trivial_descends f _).mpr t₀) ((OrbitMap.trivial_descends f _).mpr s₀))

end StackMHS.Betti.Cone
