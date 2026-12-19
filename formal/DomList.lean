import DomNear

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

variable {b : Board α ι} {i j l : ι} {d : Deck α}


structure Board.Entry (b : Board α ι) (i : ι) (Y T : Finset α) : Prop where
  inc : b.Inc i Y T
  single : b.Single i T

theorem Board.Entry.same_tip (u : b.Entry i Y T) (v : b.Entry i Y U)
    (sep : b.Separated) (s : b.Double X)
    (rel : ∀ j, b.Block j X → b.Linked i j)
    (t : Touch T X) (r : Touch U X) : T = U := by
  obtain ⟨p,hp,-,-,-,rfl,f,-⟩ := u.inc.data
  obtain ⟨q,hq,-,-,-,rfl,g,-⟩ := v.inc.data
  obtain ⟨z,xp⟩ := u.single.near f s sep rel t
  obtain ⟨-,xq⟩ := v.single.near g s sep rel r
  have dx : b.Inc i ((b.dom i).tail X) X := ⟨s.1,z,rfl⟩
  have eq := (dx.unique_tip hp xp).symm.trans (dx.unique_tip hq xq)
  have pe : p ∈ insert q ((b.dom i).tail X) := eq ▸ mem_insert_self ..
  rw [(mem_insert.mp pe).resolve_right (dx.comm.out hp)]

theorem Board.Entry.two (s : b.Entry i Y X) (t : b.Entry i Y U)
    (u : b.Entry i Y V) : X = U ∨ X = V ∨ U = V := by
  obtain ⟨p,hp,-,-,-,rfl,-⟩ := s.inc.data
  obtain ⟨q,hq,-,-,-,rfl,-⟩ := t.inc.data
  obtain ⟨x,hx,-,-,-,rfl,-⟩ := u.inc.data
  rcases repeat_three (b.dom i).two.le hp hq hx with eq|eq|eq
  · exact .inl (by rw [eq])
  · exact .inr (.inl (by rw [eq]))
  exact .inr (.inr (by rw [eq]))

theorem Board.Entry.find_tip (s : b.Entry i Y X) (t : b.Entry i Y U)
    (ne : X ≠ U) :
    ∃ p ∈ (b.dom i).core, ∃ q ∈ (b.dom i).core,
      p ≠ q ∧ X = insert p Y ∧ U = insert q Y := by
  obtain ⟨p,hp,-,-,-,rfl,-⟩ := s.inc.data
  obtain ⟨q,hq,-,-,-,rfl,-⟩ := t.inc.data
  exact ⟨_,hp,_,hq,fun e => ne (by rw [e]),rfl,rfl⟩

end Sauer.Domains
