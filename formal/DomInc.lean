import DomSaturated

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

variable {b : Board α ι} {i j l : ι} {d : Deck α}


structure Board.Inc (b : Board α ι) (i : ι) (Y T : Finset α) : Prop where
  left : b.Left T
  block : b.Block i T
  tail_eq : (b.dom i).tail T = Y

theorem Board.Inc.data (h : b.Inc i Y T) :
    ∃ p ∈ (b.dom i).core, ∃ q ∈ (b.dom i).core, p ≠ q ∧
      T = insert p Y ∧ (b.dom i).Force Y ∧ q ∉ T := by
  rw [← h.tail_eq]
  exact Board.tail h.left h.block

theorem Board.Inc.comm (h : b.Inc i Y T) : (b.dom i).Force Y := by
  obtain ⟨-,-,-,-,-,-,f,-⟩ := h.data
  exact f

theorem Board.Inc.sub (h : b.Inc i Y T) : Y ⊆ T := by
  rw [← h.tail_eq]
  exact sdiff_subset

theorem Board.Inc.meets (h : b.Inc i Y T)
    (u : A ∈ (b.dom i).offers) (e : E ∈ A) :
    Touch T ((b.dom i).row E) ↔ E ⊆ Y := by
  obtain ⟨p,hp,-,-,-,rfl,f,-⟩ := h.data
  exact Deck.touch_edge f hp u e

theorem Deck.exterior (f : d.Force Y) (R : Finset α) (h : d.Option R) :
    ¬Y ⊆ R := by
  intro inc
  obtain ⟨M,m,E,e,rfl⟩ := h
  have sub : Y ⊆ E := fun _ y => (mem_union.mp (inc y)).resolve_left
    (fun c => f.out c y)
  have z := card_le_card sub
  rw [f.1,d.sizes _ m _ e] at z
  omega

/-- The outside triple of a double at one domain is contained in a
row of the other domain. -/
theorem Board.Inc.opposite (s : b.Inc i Y T) (v : b.Block j T) (ne : i ≠ j) :
    ∃ R, (b.dom j).Option R ∧ Y ⊆ R := by
  have q := mem_powersetCard.mpr ⟨s.sub,s.comm.1⟩
  rw [← Board.all_faces s.left s.block v ne] at q
  rcases mem_union.mp q with u|u
  · obtain ⟨-,-,R,o,h⟩ := Deck.face.mp u
    exact (Deck.exterior s.comm _ o h).elim
  exact (Deck.face.mp u).2.2

theorem Board.Inc.pivot (s : b.Inc i Y T) (v : b.Block j T) (ne : i ≠ j)
    (qj : q ∈ (b.dom j).core) (out : q ∉ T) : (b.dom j).Option (insert q Y) := by
  obtain ⟨R,h,k⟩ := s.opposite v ne
  have eq := eq_of_subset_of_card_le (insert_subset (h.core_sub qj) k)
    (by rw [h.size,card_insert_of_notMem (fun y => out (s.sub y)),s.comm.1])
  rwa [eq]

end Sauer.Domains
