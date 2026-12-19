import DomOther

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

variable {b : Board α ι} {i j l : ι} {d : Deck α}


structure Board.Slot (b : Board α ι) (C : Family α) (i : ι) (Y : Finset α) : Prop where
  active : i ∈ b.active
  force : (b.dom i).Force Y
  edge : ∃ e ∈ (b.dom i).chosen, e ⊆ Y ∧ (b.dom i).row e ∈ C

theorem Board.Slot.paid (s : b.Slot C i Y) (e : E ∈ (b.dom i).chosen)
    (u : E ⊆ Y) : (b.dom i).row E ∈ C := by
  obtain ⟨f,h,v,w⟩ := s.edge
  rw [Deck.unique (b.dom i).chosen_mem s.force.1 e h u v]
  exact w

theorem Board.Slot.mono (s : b.Slot C i Y) (h : C ⊆ L) : b.Slot L i Y := by
  obtain ⟨e,m,f,v⟩ := s.edge
  exact ⟨s.active,s.force,_,m,f,h v⟩

theorem Board.Inc.slot_of (s : b.Inc i Y T)
    (h : ∀ e ∈ (b.dom i).chosen, Touch T ((b.dom i).row e) → (b.dom i).row e ∈ C) :
    b.Slot C i Y := by
  obtain ⟨e,m,f⟩ := s.comm.2.2 _ (b.dom i).chosen_mem
  exact ⟨s.block.1,s.comm,_,m,f,h _ m ((s.meets (b.dom i).chosen_mem m).mpr f)⟩

theorem Board.Slot.combine (s : b.Slot C i X) (t : b.Slot C i Y) (u : b.Slot C i Z)
    (f : (b.dom i).Force W)
    (v : ∃ e ∈ (b.dom i).chosen, e ⊆ W ∧ (e ⊆ X ∨ e ⊆ Y ∨ e ⊆ Z)) :
    b.Slot C i W := by
  obtain ⟨e,m,x,g⟩ := v
  refine ⟨s.active,f,_,m,x,?_⟩
  rcases g with h|h|h
  · exact s.paid m h
  · exact t.paid m h
  exact u.paid m h

end Sauer.Domains
