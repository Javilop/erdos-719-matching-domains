import DomTree

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

variable {b : Board α ι} {i j l : ι} {d : Deck α}

open scoped Classical
variable {r s : ι × Finset α}


def Board.slots (b : Board α ι) (C : Family α) :=
  (b.active ×ˢ (b.fam.biUnion id).powersetCard 3).filter fun r => b.Slot C r.1 r.2

theorem Board.Slot.ambient (s : b.Slot C i Y) : Y ⊆ b.fam.biUnion id := by
  intro a m
  obtain ⟨-,-,R,o,h,-⟩ := Deck.hits_point s.force m
  exact mem_biUnion.mpr ⟨_,b.valid i s.active R o,h⟩

theorem Board.in_slots : r ∈ b.slots C ↔ b.Slot C r.1 r.2 := by
  rw [slots,mem_filter]
  exact ⟨And.right,fun h => ⟨mem_product.mpr ⟨h.active,
    mem_powersetCard.mpr ⟨h.ambient,h.force.1⟩⟩,h⟩⟩

theorem Board.contains_slot : (i,Y) ∈ b.slots C ↔ b.Slot C i Y := Board.in_slots

theorem Board.Slot.single (s : b.Slot {R} i Y) :
    R ∈ b.chosen i ∧ (b.dom i).tail R ⊆ Y ∧ ((b.dom i).tail R).card = 2 := by
  obtain ⟨e,m,f,g⟩ := s.edge
  have eq := mem_singleton.mp g
  rw [← eq,Deck.tail_row (b.dom i).chosen_mem m]
  exact ⟨mem_image_of_mem _ m,f,(b.dom i).sizes _ (b.dom i).chosen_mem _ m⟩

theorem at_most_two {γ : Type*} {A : Finset γ}
    (h : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x = y ∨ x = z ∨ y = z) : A.card ≤ 2 := by
  by_contra! deny
  obtain ⟨x,u,y,v,ne⟩ := one_lt_card.mp (show 1 < A.card by omega)
  have sub : A ⊆ {x,y} := by
    intro z m
    rcases (h _ u _ v _ m).resolve_left ne with eq|eq
    · exact mem_insert.mpr (.inl eq.symm)
    exact mem_insert_of_mem (mem_singleton.mpr eq.symm)
  exact (not_lt_of_ge ((card_le_card sub).trans card_le_two)) deny

theorem Board.single_count (b : Board α ι) (R : Finset α) :
    (b.slots {R}).card ≤ 2 := by
  apply at_most_two
  rintro ⟨i,X⟩ u ⟨j,Y⟩ v ⟨l,Z⟩ t
  have x := Board.contains_slot.mp u
  have y := Board.contains_slot.mp v
  have z := Board.contains_slot.mp t
  obtain rfl := Board.only x.active y.active x.single.1 y.single.1
  obtain rfl := Board.only x.active z.active x.single.1 z.single.1
  rcases Deck.two_positions x.single.2.2 x.force y.force z.force
      x.single.2.1 y.single.2.1 z.single.2.1 with h|h|h
  · exact .inl (by rw [h])
  · exact .inr (.inl (by rw [h]))
  exact .inr (.inr (by rw [h]))

theorem Board.slot_count (b : Board α ι) (C : Family α) :
    (b.slots C).card ≤ 2 * C.card := by
  have inc : b.slots C ⊆ C.biUnion fun R => b.slots {R} := by
    intro r m
    have s := Board.in_slots.mp m
    obtain ⟨e,g,h,w⟩ := s.edge
    exact mem_biUnion.mpr ⟨_,w,Board.in_slots.mpr
      ⟨s.active,s.force,_,g,h,mem_singleton_self _⟩⟩
  have t := (card_le_card inc).trans (card_biUnion_le.trans
    (sum_le_sum (s := C) fun R _ => b.single_count R))
  rwa [sum_const,smul_eq_mul,mul_comm] at t

end Sauer.Domains
