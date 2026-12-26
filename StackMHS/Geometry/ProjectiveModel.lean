module

public import StackMHS.Geometry.Compactified
public import StackMHS.Geometry.Proj.BaseChange

/-!
# Projective compactifications

For the global definition of quasi-projectivity, take the scheme-theoretic
image of a quasi-projective embedding. This works in all characteristics
and allows singular and nonreduced schemes. Smooth compactifications with
normal crossings boundary use the separate resolution theorem.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace StackMHS.Compactification

variable {S : Scheme.{0}} (U : SFT S)

theorem exists_projective [IsQuasiProjective U.π] :
    ∃ A : Compactification U, IsProjective A.ambient.π := by
  obtain ⟨ι, hι, g, hg⟩ := IsQuasiProjective.embedding (f := U.π)
  let e := prod.lift U.π g
  have : QuasiCompact (e ≫ prod.fst) := by
    unfold e
    rw [prod.lift_fst]
    infer_instance
  have : QuasiCompact e := QuasiCompact.of_comp e prod.fst
  let p : e.image ⟶ S := e.imageι ≫ prod.fst
  have hp : IsProjective p := by
    refine ⟨ι, hι, e.imageι ≫ prod.snd, ?_⟩
    have he : prod.lift p (e.imageι ≫ prod.snd) = e.imageι := by
      apply prod.hom_ext <;> simp [p]
    rw [he]
    infer_instance
  have h := IsProjective.isProper p
  let P : SFT S := { X := e.image, π := p, sft := {} }
  refine ⟨{ ambient := P
            proper := h
            j := ⟨e.toImage, ?_⟩
            isOpen := (inferInstance : IsOpenImmersion e.toImage)
            dense := Geometry.dominant_toImage e }, hp⟩
  change e.toImage ≫ e.imageι ≫ prod.fst = U.π
  rw [← Category.assoc, Scheme.Hom.toImage_imageι]
  exact prod.lift_fst ..

theorem quasiProjective_iff :
    IsQuasiProjective U.π ↔ ∃ A : Compactification U, IsProjective A.ambient.π := by
  refine ⟨fun _ => exists_projective U, ?_⟩
  rintro ⟨A, hA⟩
  have := IsProjective.isQuasiProjective A.ambient.π
  rw [← A.j.over]
  exact IsQuasiProjective.comp_isImmersion _ _

theorem exists_of_quasiProjective [IsQuasiProjective U.π] :
    Nonempty (Compactification U) :=
  (exists_projective U).elim fun A _ => ⟨A⟩

end StackMHS.Compactification
