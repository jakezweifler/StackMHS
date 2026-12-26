module

public import StackMHS.Geometry.CompactifiedPair

/-!
# Equivariant compactification for a finite group action

Start with any compactification. Take the common refinement of its
translates using successive scheme-theoretic closures. We prove a
universal property of this construction for extensions of arbitrary
morphisms on the open parts. The action then extends by permuting the
translates, and schematic density proves the group laws.

This construction does not supply smoothness or a normal crossings divisor.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace StackMHS.Compactification

variable {S : Scheme.{0}} {V U : SFT S} {T : Compactification V}
  {A B : Compactification U} {k : V ⟶ U}

/-- Every pair of extensions factors through the closure of the diagonal. -/
def Extension.toCommon (l : Extension T A k) (r : Extension T B k) :
    Extension T (common A B) k := by
  let d := graph A B (𝟙 U)
  let p := pullback.lift l.map.hom r.map.hom (l.map.over.trans r.map.over.symm)
  have hp : T.j.hom ≫ p = k.hom ≫ d := by
    apply pullback.hom_ext
    · simp only [Category.assoc, p, d, pullback.lift_fst, graph_fst]
      exact congrArg SFT.Hom.hom l.comm
    · simp only [Category.assoc, p, d, pullback.lift_snd, graph_snd, Category.id_comp]
      exact congrArg SFT.Hom.hom r.comm
  have hl : d.imageι.ker ≤ p.ker := by
    change d.ker.subschemeι.ker ≤ p.ker
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact (k.hom.le_ker_comp d).trans_eq (by
      rw [← hp, Scheme.Hom.ker_comp, T.j.hom.ker_eq_bot, Scheme.IdealSheafData.map_bot])
  let m := IsClosedImmersion.lift d.imageι p hl
  have hm : m ≫ d.imageι = p := IsClosedImmersion.lift_fac _ _ hl
  refine ⟨⟨m, ?_⟩, SFT.Hom.ext ?_⟩
  · change m ≫ d.imageι ≫ pullback.fst A.ambient.π B.ambient.π ≫ A.ambient.π = _
    rw [← Category.assoc, hm]
    simp only [p, pullback.lift_fst_assoc, l.map.over]
  · change T.j.hom ≫ m = k.hom ≫ d.toImage
    apply (cancel_mono d.imageι).mp
    rw [Category.assoc, hm, hp, Category.assoc, d.toImage_imageι]

/-- A finite nonempty family admits a common refinement through which
every simultaneous extension on the open part factors. -/
theorem finite_refinement {ι : Type*} (P : ι → Compactification U)
    (t : Finset ι) (ht : t.Nonempty) :
    ∃ R : Compactification U, (∀ i ∈ t, Nonempty (R ⟶ P i)) ∧
      ∀ (V : SFT S) (T : Compactification V) (k : V ⟶ U),
        (∀ i ∈ t, Nonempty (Extension T (P i) k)) → Nonempty (Extension T R k) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty ht).elim
  | @insert i t _ ih =>
    by_cases h : t.Nonempty
    · obtain ⟨R, hR, lR⟩ := ih h
      refine ⟨common (P i) R, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | h'
        · exact ⟨first _ _⟩
        · exact ⟨second _ _ ≫ (hR j h').some⟩
      · intro V T k l
        have h₁ := (l i (Finset.mem_insert_self _ _)).some
        have h₂ := (lR V T k fun j hj => l j (Finset.mem_insert_of_mem hj)).some
        exact ⟨h₁.toCommon h₂⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨P i, by simpa using (show Nonempty (P i ⟶ P i) from ⟨𝟙 _⟩), fun _ _ _ l => l i (by simp)⟩

variable {G : Type} [Group G] (A : Compactification U) (a : G →* End U)

/-- Change the parametrization of the open part by g. -/
def translate (g : G) : Compactification U where
  ambient := A.ambient
  j := (a g).asHom ≫ A.j
  isOpen := by
    have : IsIso (a g).asHom := (isUnit_iff_isIso _).mp ((Group.isUnit g).map a)
    rw [SFT.comp_hom]
    infer_instance
  dense := by
    have : IsIso (a g).asHom := (isUnit_iff_isIso _).mp ((Group.isUnit g).map a)
    constructor
    rw [SFT.comp_hom, Scheme.Hom.ker_comp_of_isIso, A.j.hom.ker_eq_bot]

/-- A lift to the ambient scheme of a given action on the open. -/
structure Action where
  ambient : G →* End A.ambient
  comm : ∀ g, A.j ≫ (ambient g).asHom = (a g).asHom ≫ A.j

/-- Schematic density forces independently extended automorphisms
to obey the group laws. -/
def actionOfExtensions (l : ∀ g, Extension A A (a g).asHom) : Action A a where
  ambient :=
    { toFun := fun g => End.of (l g).map
      map_one' := by
        apply End.ext
        let e : Extension A A (a 1).asHom := ⟨𝟙 _, by
          rw [map_one, End.one_asHom, Category.id_comp, Category.comp_id]⟩
        exact congrArg Extension.map (Subsingleton.elim (l 1) e)
      map_mul' := by
        intro g h
        apply End.ext
        let e : Extension A A (a (g*h)).asHom := ⟨(l h).map ≫ (l g).map, by
          rw [map_mul, End.mul_asHom, ← Category.assoc, (l h).comm, Category.assoc,
            (l g).comm, Category.assoc]⟩
        exact congrArg Extension.map (Subsingleton.elim (l (g*h)) e) }
  comm g := (l g).comm

/-- Every compactification of an SFT scheme with finite group action
is dominated by an equivariant compactification. -/
theorem exists_equivariant [Finite G] :
    ∃ R : Compactification U, Nonempty (R ⟶ A) ∧ Nonempty (Action R a) := by
  let := Fintype.ofFinite G
  obtain ⟨R, hR, lR⟩ := finite_refinement (A.translate a) Finset.univ Finset.univ_nonempty
  let p := fun g => (hR g (Finset.mem_univ g)).some
  have e (g h : G) : Extension R (A.translate a h) (a g).asHom := by
    refine ⟨(p (h*g)).map, ?_⟩
    refine (p (h*g)).comm.trans ?_
    change (a (h*g)).asHom ≫ A.j = (a g).asHom ≫ (a h).asHom ≫ A.j
    rw [map_mul, End.mul_asHom, Category.assoc]
  let l := fun g => (lR U R (a g).asHom (fun h _ => ⟨e g h⟩)).some
  refine ⟨R, ⟨⟨(p 1).map, ?_⟩⟩, ⟨actionOfExtensions R a l⟩⟩
  refine (p 1).comm.trans ?_
  change (a 1).asHom ≫ A.j = A.j
  rw [map_one, End.one_asHom, Category.id_comp]

/-- A chosen equivariant refinement. -/
def refinement [Finite G] : Compactification U := (A.exists_equivariant a).choose

def refinementHom [Finite G] : A.refinement a ⟶ A :=
  (A.exists_equivariant a).choose_spec.1.some

def refinementAction [Finite G] : Action (A.refinement a) a :=
  (A.exists_equivariant a).choose_spec.2.some

namespace Action

variable {A a} (r : Action A a) (g : G)

def extend : Extension A A (a g).asHom := ⟨(r.ambient g).asHom, r.comm g⟩

local instance proper : IsProper (a g).asHom.hom := by
  have : IsIso (a g).asHom := (isUnit_iff_isIso _).mp ((Group.isUnit g).map a)
  infer_instance

/-- The action uniquely determines an action on the pair, including the
reduced boundary. -/
def pair : G →* End (Arrow.mk A.inclusion) where
  toFun g := End.of (r.extend g).pair
  map_one' := by
    apply End.ext
    apply Extension.pair_ext
    exact congrArg End.asHom (map_one r.ambient)
  map_mul' g h := by
    apply End.ext
    apply Extension.pair_ext
    exact congrArg End.asHom (map_mul r.ambient g h)

def boundary : G →* End A.boundary :=
  (Arrow.leftFunc.mapEnd (Arrow.mk A.inclusion)).comp r.pair

@[reassoc] theorem boundary_comm :
    (r.boundary g).asHom ≫ A.inclusion = A.inclusion ≫ (r.ambient g).asHom :=
  (r.extend g).boundary_comm

theorem boundary_unique (b : G →* End A.boundary)
    (h : ∀ g, (b g).asHom ≫ A.inclusion = A.inclusion ≫ (r.ambient g).asHom) :
    r.boundary = b := by
  ext1 g
  apply End.ext
  exact congrArg Arrow.Hom.left
    (Extension.pair_ext (u := (r.extend g).pair)
      (v := Arrow.homMk' (b g).asHom (r.ambient g).asHom (h g)) rfl)

end Action

namespace Action

variable {G H : Type} [Group G] [Group H] {A : Compactification U}
  {a : G →* End U} {b : H →* End V} (r : Action A a) (t : Action T b)
  (φ : G →* H) {f : U ⟶ V} (l : Extension A T f)
  (e : ∀ g, (a g).asHom ≫ f = f ≫ (b (φ g)).asHom)

include e in
/-- Equivariance on the open parts forces equivariance of every extension. -/
@[reassoc] theorem ambient_comm (g : G) :
    (r.ambient g).asHom ≫ l.map = l.map ≫ (t.ambient (φ g)).asHom := by
  let m := (r.extend g).comp l
  let n : Extension A T ((a g).asHom ≫ f) :=
    ⟨l.map ≫ (t.ambient (φ g)).asHom, by
      rw [e, ← Category.assoc, l.comm, Category.assoc, t.comm, Category.assoc]⟩
  exact congrArg Extension.map (Subsingleton.elim m n)

include e in
@[reassoc] theorem boundaryMap_comm [IsProper f.hom] (g : G) :
    (r.boundary g).asHom ≫ l.boundaryMap =
      l.boundaryMap ≫ (t.boundary (φ g)).asHom := by
  have h : (r.pair g).asHom ≫ l.pair = l.pair ≫ (t.pair (φ g)).asHom :=
    Extension.pair_ext (r.ambient_comm t φ l e g)
  exact congrArg Arrow.Hom.left h

end Action

/-- After equivariant refinement of the source, any map to a compactified
target admits an extension. For an equivariant map of open parts the
extension is automatically equivariant by `Action.ambient_comm`. -/
theorem exists_equivariant_extension [Finite G] (T : Compactification V) (f : U ⟶ V) :
    ∃ R : Compactification U, Nonempty (R ⟶ A) ∧ Nonempty (Action R a) ∧
      Nonempty (Extension R T f) := by
  let P := graphClosure A T f
  exact ⟨P.refinement a, ⟨P.refinementHom a ≫ graphFirst A T f⟩, ⟨P.refinementAction a⟩,
    ⟨Extension.pre (P.refinementHom a) (graphSecond A T f)⟩⟩

end StackMHS.Compactification
