module

public import StackMHS.Geometry.OrbitTestCover
public import StackMHS.Geometry.CechPresentation

/-!
# Čech homomorphisms from transition arrows

Use the product over the base in SFT to check the cocycle on triples.
The Stacks kernel pair has source the second projection, so the
transition with source i and target k takes the pair in reverse order.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Groupoids

namespace StackMHS.Descent.Groupoid.OrbitTest

variable {S : Scheme.{0}} {G : GroupoidScheme S} [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    {A B : SFT S}

abbrev over {Z : Over S} [IsSFT Z.hom] (f : A ⟶ ofOver Z) :
    Over.mk A.π ⟶ Z := Over.homMk f.hom f.over

abbrev overMap (f : A ⟶ B) : Over.mk A.π ⟶ Over.mk B.π := Over.homMk f.hom f.over

theorem over_ext {Z : Over S} [IsSFT Z.hom] {f g : A ⟶ ofOver Z}
    (e : over f = over g) : f = g :=
  SFT.Hom.ext (congrArg Over.Hom.left e)

/-- The composite of generalized arrows, in Stacks order. -/
def comp (a b : A ⟶ arrows G) (w : a ≫ source G = b ≫ target G) : A ⟶ arrows G :=
  have : IsSFT (Over.mk A.π).hom := A.sft
  mapOver (G.compose (over a) (over b) (Over.OverMorphism.ext (congrArg SFT.Hom.hom w)))

theorem comp_congr {a b a' b' : A ⟶ arrows G} {w w'} (ha : a = a') (hb : b = b') :
    comp a b w = comp a' b' w' := by subst ha hb; rfl

theorem pre_comp (u : B ⟶ A) (a b : A ⟶ arrows G) (w : a ≫ source G = b ≫ target G) :
    u ≫ comp a b w =
      comp (u ≫ a) (u ≫ b) (by rw [Category.assoc, w, Category.assoc]) :=
  SFT.Hom.ext (congrArg Over.Hom.left (groupoidCompose_pre G (overMap u) (over a) (over b)
    (Over.OverMorphism.ext (congrArg SFT.Hom.hom w))))

namespace CechMap

variable {Y : SFT S} (V : SFT Y.X)

abbrev pair := V.prod V
abbrev triple := V.prod (pair V)

def diag : V ⟶ pair V := SFT.pair (𝟙 _) (𝟙 _)
def xy : triple V ⟶ pair V :=
  SFT.pair (SFT.fst _ _) (SFT.snd _ _ ≫ SFT.fst _ _)
def yz : triple V ⟶ pair V := SFT.snd _ _
def xz : triple V ⟶ pair V :=
  SFT.pair (SFT.fst _ _) (SFT.snd _ _ ≫ SFT.snd _ _)

def projection (Y : SFT S) (V : SFT Y.X) : V.post Y.π ⟶ Y := ⟨V.π, rfl⟩

abbrev cover (Y : SFT S) (V : SFT Y.X) := overMap (projection Y V)

abbrev first {A B : SFT Y.X} := overMap ((SFT.fst A B).post Y.π)
abbrev second {A B : SFT Y.X} := overMap ((SFT.snd A B).post Y.π)

variable {V} {T : Over S}

private theorem pair_ext {A B : SFT Y.X}
    {u v : T ⟶ Over.mk ((A.prod B).post Y.π).π}
    (h : u ≫ first = v ≫ first) (k : u ≫ second = v ≫ second) : u = v :=
  Over.OverMorphism.ext ((SFT.prod_pb A B).hom_ext
    (congrArg Over.Hom.left h) (congrArg Over.Hom.left k))

def combine {A B : SFT Y.X}
    (a : T ⟶ Over.mk (A.post Y.π).π) (b : T ⟶ Over.mk (B.post Y.π).π)
    (h : a ≫ cover Y A = b ≫ cover Y B) :
    T ⟶ Over.mk ((A.prod B).post Y.π).π :=
  Over.homMk ((SFT.prod_pb A B).lift a.left b.left (congrArg Over.Hom.left h)) (by
    change _ ≫ (SFT.fst A B).hom ≫ A.π ≫ Y.π = T.hom
    erw [(SFT.prod_pb A B).lift_fst_assoc]
    exact Over.w a)

@[reassoc (attr := simp)]
private theorem combine_first {A B : SFT Y.X}
    (a : T ⟶ Over.mk (A.post Y.π).π) (b : T ⟶ Over.mk (B.post Y.π).π) (w) :
    combine a b w ≫ first = a :=
  Over.OverMorphism.ext ((SFT.prod_pb A B).lift_fst ..)

@[reassoc (attr := simp)]
private theorem combine_second {A B : SFT Y.X}
    (a : T ⟶ Over.mk (A.post Y.π).π) (b : T ⟶ Over.mk (B.post Y.π).π) (w) :
    combine a b w ≫ second = b :=
  Over.OverMorphism.ext ((SFT.prod_pb A B).lift_snd ..)

variable (Y V)

def flip : (cechGroupoid (cover Y V)).arrows ⟶ Over.mk ((pair V).post Y.π).π :=
  combine (pullback.snd _ _) (pullback.fst _ _) pullback.condition.symm

@[reassoc (attr := simp)]
private theorem flip_first :
    flip Y V ≫ first = (cechGroupoid (cover Y V)).source :=
  combine_first ..

@[reassoc (attr := simp)]
private theorem flip_second :
    flip Y V ≫ second = (cechGroupoid (cover Y V)).target :=
  combine_second ..

private theorem flip_id :
    (cechGroupoid (cover Y V)).identity ≫ flip Y V = overMap ((diag V).post Y.π) := by
  apply pair_ext
  · erw [Category.assoc, flip_first, GroupoidScheme.source_identity]
    exact (congrArg (fun m : V ⟶ V => overMap (m.post Y.π))
      (SFT.pair_fst (𝟙 V) (𝟙 V))).symm
  · erw [Category.assoc, flip_second, GroupoidScheme.target_identity]
    exact (congrArg (fun m : V ⟶ V => overMap (m.post Y.π))
      (SFT.pair_snd (𝟙 V) (𝟙 V))).symm

set_option maxHeartbeats 500000 in
private theorem triple_lift (f g : T ⟶ (cechGroupoid (cover Y V)).arrows)
    (h : f ≫ (cechGroupoid (cover Y V)).source = g ≫ (cechGroupoid (cover Y V)).target) :
    ∃ u : T ⟶ Over.mk ((triple V).post Y.π).π,
      u ≫ overMap ((yz V).post Y.π) = f ≫ flip Y V ∧
      u ≫ overMap ((xy V).post Y.π) = g ≫ flip Y V ∧
      u ≫ overMap ((xz V).post Y.π) = (cechGroupoid (cover Y V)).compose f g h ≫ flip Y V := by
  let C := cechGroupoid (cover Y V)
  have he : (g ≫ C.source) ≫ cover Y V = (f ≫ flip Y V) ≫ cover Y (pair V) := by
    have ep : C.source ≫ cover Y V = C.target ≫ cover Y V := pullback.condition.symm
    have e : cover Y (pair V) = first ≫ cover Y V := rfl
    calc
      _ = g ≫ C.source ≫ cover Y V := Category.assoc _ _ _
      _ = g ≫ C.target ≫ cover Y V := congrArg (g ≫ ·) ep
      _ = (g ≫ C.target) ≫ cover Y V := (Category.assoc _ _ _).symm
      _ = (f ≫ C.source) ≫ cover Y V := congrArg (· ≫ cover Y V) h.symm
      _ = (f ≫ flip Y V ≫ first) ≫ cover Y V :=
        congrArg (fun m => (f ≫ m) ≫ cover Y V) (flip_first Y V).symm
      _ = ((f ≫ flip Y V) ≫ first) ≫ cover Y V :=
        congrArg (· ≫ cover Y V) (Category.assoc _ _ _).symm
      _ = (f ≫ flip Y V) ≫ first ≫ cover Y V := Category.assoc _ _ _
      _ = _ := congrArg ((f ≫ flip Y V) ≫ ·) e.symm
  let u := combine (g ≫ C.source) (f ≫ flip Y V) he
  have u₁ : u ≫ first = g ≫ C.source := combine_first ..
  have u₂ : u ≫ second = f ≫ flip Y V := combine_second ..
  have h₁ : overMap ((xy V).post Y.π) ≫ first = first :=
    congrArg (fun m : triple V ⟶ V => overMap (m.post Y.π)) (SFT.pair_fst ..)
  have h₂ : overMap ((xy V).post Y.π) ≫ second = second ≫ first :=
    congrArg (fun m : triple V ⟶ V => overMap (m.post Y.π)) (SFT.pair_snd ..)
  have h₃ : overMap ((xz V).post Y.π) ≫ first = first :=
    congrArg (fun m : triple V ⟶ V => overMap (m.post Y.π)) (SFT.pair_fst ..)
  have h₄ : overMap ((xz V).post Y.π) ≫ second = second ≫ second :=
    congrArg (fun m : triple V ⟶ V => overMap (m.post Y.π)) (SFT.pair_snd ..)
  refine ⟨u, u₂, pair_ext ?_ ?_, pair_ext ?_ ?_⟩
  · rw [Category.assoc, h₁, u₁, Category.assoc, flip_first]
    rfl
  · rw [Category.assoc, h₂, ← Category.assoc, u₂, Category.assoc, flip_first,
      Category.assoc, flip_second]
    exact h
  · rw [Category.assoc, h₃, u₁, Category.assoc, flip_first]
    exact (groupoidCompose_source C f g h).symm
  · rw [Category.assoc, h₄, ← Category.assoc, u₂, Category.assoc, flip_second,
      Category.assoc, flip_second]
    exact (groupoidCompose_target C f g h).symm

/-- From the threefold product law to a homomorphism tested on all schemes. -/
def hom (q : V.post Y.π ⟶ objects G) (r : (pair V).post Y.π ⟶ arrows G)
    (hs : r ≫ source G = (SFT.fst V V).post Y.π ≫ q)
    (ht : r ≫ target G = (SFT.snd V V).post Y.π ≫ q)
    (hi : (diag V).post Y.π ≫ r = q ≫ identity G)
    (hw : ((yz V).post Y.π ≫ r) ≫ source G = ((xy V).post Y.π ≫ r) ≫ target G)
    (hc : comp ((yz V).post Y.π ≫ r) ((xy V).post Y.π ≫ r) hw = (xz V).post Y.π ≫ r) :
    GroupoidScheme.Hom (cechGroupoid (cover Y V)) G where
  mapObjects := over q
  mapArrows := flip Y V ≫ over r
  map_source := by
    have e : over r ≫ G.source = first ≫ over q :=
      Over.OverMorphism.ext (congrArg SFT.Hom.hom hs)
    rw [Category.assoc, e, ← Category.assoc, flip_first]
    rfl
  map_target := by
    have e : over r ≫ G.target = second ≫ over q :=
      Over.OverMorphism.ext (congrArg SFT.Hom.hom ht)
    rw [Category.assoc, e, ← Category.assoc, flip_second]
    rfl
  map_identity := by
    rw [← Category.assoc, flip_id]
    exact Over.OverMorphism.ext (congrArg SFT.Hom.hom hi.symm)
  map_comp := by
    intro T f g h w
    obtain ⟨u, hu, hv, hz⟩ := triple_lift Y V f g h
    let a := overMap ((yz V).post Y.π) ≫ over r
    let b := overMap ((xy V).post Y.π) ≫ over r
    have hw' : a ≫ G.source = b ≫ G.target :=
      Over.OverMorphism.ext (congrArg SFT.Hom.hom hw)
    have e : G.compose a b hw' = overMap ((xz V).post Y.π) ≫ over r :=
      Over.OverMorphism.ext (congrArg SFT.Hom.hom hc)
    rw [← Category.assoc _ (flip Y V), ← hz, Category.assoc, ← e, groupoidCompose_pre]
    apply groupoidCompose_arrow_eq
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ over r) hu).trans (Category.assoc _ _ _))
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ over r) hv).trans (Category.assoc _ _ _))

end CechMap

end StackMHS.Descent.Groupoid.OrbitTest
