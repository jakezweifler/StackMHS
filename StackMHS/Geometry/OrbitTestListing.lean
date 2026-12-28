module

public import StackMHS.Geometry.OrbitTestTuples
public import StackMHS.Geometry.ProperOrbitLocal
public import StackMHS.Geometry.PD.Smooth

/-!
# A dense étale family with all its transition arrows

Record the common source as coordinate zero to obtain a dominant
coordinate. All the transition arrows come from composing one member
of the tuple with the inverse of another in the evaluation groupoid.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Groupoids

namespace StackMHS.Descent.Groupoid.OrbitTest

local notation "s₀" => Sp.pt (RingHom.id ℂ)

variable (G : GroupoidScheme (Sp ℂ)) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]

/-- A smooth chart of the stack with a finite list of arrows exhausting
each orbit. The source is indexed by zero. -/
structure Listing where
  T : SchFT ℂ
  [quasiProjective : IsQuasiProjective T.π]
  n : ℕ
  point : Fin (n+1) → (T ⟶ objects G)
  [etale (i) : Etale (point i).hom]
  [dominant : IsDominant (point 0).hom]
  arrow : Fin (n+1) → (T ⟶ arrows G)
  src (i) : arrow i ≫ source G = point 0
  tgt (i) : arrow i ≫ target G = point i
  covers (x : T.pt s₀) (a : (arrows G).pt s₀) :
    (source G).pt a = (point 0).pt x → ∃ i, (target G).pt a = (point i).pt x

attribute [instance] Listing.quasiProjective Listing.etale Listing.dominant

private theorem quasiProjective_tuples [IsQuasiProjective (objects G).π]
    [IsQuasiProjective (arrows G).π] (n : ℕ) : IsQuasiProjective (tuples G n).π := by
  have : IsQuasiProjective ((source G).hom ≫ (objects G).π) := by
    rw [(source G).over]
    infer_instance
  have hp : IsQuasiProjective (fiber G).π :=
    IsQuasiProjective.of_comp (source G).hom (objects G).π
  have := SFT.power_property (@IsQuasiProjective : MorphismProperty Scheme.{0})
    (A := fiber G) hp n
  exact IsQuasiProjective.comp ((fiber G).power n).π (objects G).π

theorem exists_listing [Etale (source G).hom] [IsQuasiProjective (objects G).π]
    [IsQuasiProjective (arrows G).π] : Nonempty (Listing G) := by
  have : CompactSpace (arrows G).X := QuasiCompact.compactSpace_of_compactSpace (arrows G).π
  obtain ⟨n, hn⟩ := dense_interior G
  let U : (tuples G n).X.Opens := ⟨interior (full G n), isOpen_interior⟩
  let T := (tuples G n).openSub U
  let j : T ⟶ tuples G n := (tuples G n).openImm U
  have := quasiProjective_tuples G n
  have : IsQuasiProjective T.π := by
    rw [← j.over]
    exact IsQuasiProjective.comp_isImmersion _ _
  have : IsOpenImmersion j.hom := inferInstanceAs (IsOpenImmersion U.ι)
  let f : Fin (n+1) → (T ⟶ objects G) :=
    Fin.cases (j ≫ base G n) (fun i => j ≫ entry G i ≫ target G)
  let a : Fin (n+1) → (T ⟶ arrows G) :=
    Fin.cases (j ≫ base G n ≫ identity G) (fun i => j ≫ entry G i)
  have : ∀ i, Etale (f i).hom := by
    have := target_etale_of_source G
    refine Fin.cases ?_ (fun i => ?_)
    · change Etale (j.hom ≫ (base G n).hom)
      infer_instance
    · change Etale (j.hom ≫ (entry G i).hom ≫ (target G).hom)
      infer_instance
  have : IsDominant (f 0).hom := by
    constructor
    change Dense (Set.range ((base G n).hom ∘ j.hom))
    rw [Set.range_comp, show j.hom = U.ι from rfl, U.range_ι]
    exact hn
  refine ⟨{ T := T, n := n, point := f, arrow := a, src := ?_, tgt := ?_, covers := ?_ }⟩
  · refine Fin.cases ?_ (fun i => ?_)
    · change (j ≫ base G n ≫ mapOver G.identity) ≫ mapOver G.source = j ≫ base G n
      rw [Category.assoc, Category.assoc, ← mapOver_comp, G.source_identity, mapOver_id,
        Category.comp_id]
    · change (j ≫ entry G i) ≫ source G = j ≫ base G n
      rw [Category.assoc, entry_source]
  · refine Fin.cases ?_ (fun i => ?_)
    · change (j ≫ base G n ≫ mapOver G.identity) ≫ mapOver G.target = j ≫ base G n
      rw [Category.assoc, Category.assoc, ← mapOver_comp, G.target_identity, mapOver_id,
        Category.comp_id]
    · exact Category.assoc j (entry G i) (target G)
  · intro x b hb
    have hx : (j.pt x).val.support ∈ full G n := by
      rw [SFT.pt_val, Scheme.pt.support_pt]
      exact interior_subset x.val.support.property
    obtain ⟨i, hi⟩ := list_of_full G (j.pt x) hx b hb
    refine ⟨i.succ, ?_⟩
    change _ = (j ≫ entry G i ≫ target G).pt x
    rwa [SFT.pt_comp, SFT.pt_comp]

namespace Listing

variable {G} (E : Listing G)

abbrev index := Fin (E.n+1)

def obj (i : E.index) : G.Evaluation (Over.mk E.T.π) :=
  Over.homMk (E.point i).hom (E.point i).over

def edge (i : E.index) : E.obj 0 ⟶ E.obj i where
  arrow := Over.homMk (E.arrow i).hom (E.arrow i).over
  source_eq := Over.OverMorphism.ext (congrArg SFT.Hom.hom (E.src i))
  target_eq := Over.OverMorphism.ext (congrArg SFT.Hom.hom (E.tgt i))

def edgeTo (i j : E.index) : E.obj i ⟶ E.obj j := inv (E.edge i) ≫ E.edge j

@[simp] theorem edgeTo_self (i : E.index) : E.edgeTo i i = 𝟙 _ := by simp [edgeTo]

@[simp] theorem edgeTo_comp (i j k : E.index) :
    E.edgeTo i j ≫ E.edgeTo j k = E.edgeTo i k := by simp [edgeTo]

/-- Transition from coordinate i to coordinate j. -/
def transition (i j : E.index) : E.T ⟶ arrows G :=
  ⟨(E.edgeTo i j).arrow.left, Over.w _⟩

@[reassoc (attr := simp)]
theorem transition_source (i j : E.index) : E.transition i j ≫ source G = E.point i :=
  SFT.Hom.ext (congrArg Over.Hom.left (E.edgeTo i j).source_eq)

@[reassoc (attr := simp)]
theorem transition_target (i j : E.index) : E.transition i j ≫ target G = E.point j :=
  SFT.Hom.ext (congrArg Over.Hom.left (E.edgeTo i j).target_eq)

end Listing

end StackMHS.Descent.Groupoid.OrbitTest
