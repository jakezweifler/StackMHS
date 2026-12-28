module

import StackMHS.Duality.EtaleFrame

open AlgebraicGeometry CategoryTheory
open StackMHS.Betti.FiniteTransfer

noncomputable section

variable {E X : SchFT ℂ} (p : E ⟶ X) [IsProper p.hom] [Etale p.hom]
  {n : ℕ} (h : ∀ x : X.pt (Sp.pt (RingHom.id ℂ)),
    Nat.card (fiber (Sp.pt (RingHom.id ℂ)) p x) = n+1)

include h in
example : Frame (Sp.pt (RingHom.id ℂ)) p := fullFrame _ p h

example (i : Fin (n+1)) : IsProper ((fullFrame _ p h).u i).hom := inferInstance

example (i : Fin (n+1)) : Etale ((fullFrame _ p h).u i).hom := inferInstance

example (y : E.pt (Sp.pt (RingHom.id ℂ)))
    (h₃ : ∀ x : X.pt (Sp.pt (RingHom.id ℂ)), Nat.card (fiber (Sp.pt (RingHom.id ℂ)) p x) = 3) :
    Nat.card (fiber (Sp.pt (RingHom.id ℂ)) ((fullFrame _ p h₃).u (1 : Fin 3)) y) = 2 :=
  card_fullFrame_u _ p h₃ (1 : Fin 3) y

example (x : X.pt (Sp.pt (RingHom.id ℂ)))
    (h₃ : ∀ x : X.pt (Sp.pt (RingHom.id ℂ)), Nat.card (fiber (Sp.pt (RingHom.id ℂ)) p x) = 3) :
    Nat.card (fiber (Sp.pt (RingHom.id ℂ)) (fullFrame _ p h₃).g x) = 6 :=
  card_fullFrame_g _ p h₃ x

#check fullFrame
#check card_fullFrame_g
#check card_fullFrame_u
#print axioms fiberLabels
#print axioms tupleEquiv
#print axioms proper_tupleBase
#print axioms etale_tupleBase
#print axioms tuplePerm
#print axioms fullFrame
#print axioms entryFiberPerm
#print axioms proper_fullFrame_u
#print axioms etale_fullFrame_u
#print axioms card_fullFrame_g
#print axioms card_fullFrame_u
#print axioms surjective_fullFrame_g
#print axioms surjective_fullFrame_u
