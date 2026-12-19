import DomThree

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a b : α} {F C L A B I : Family α}

variable {d : Deck α}

theorem Deck.tetrahedron (x : d.Force X) (y : d.Force Y) (z : d.Force Z)
    (xy : X ≠ Y) (xz : X ≠ Z) (yz : Y ≠ Z)
    (t : Touch X Y) (u : Touch X Z) : X ⊆ Y ∪ Z := by
  intro a ax
  by_contra out
  have n := not_or.mp (mt mem_union.mpr out)
  have e := card_erase_of_mem ax
  rcases Deck.two_positions (by show (X.erase a).card = 2; rw [e,x.1])
      x y z (erase_subset ..) (t.side ax n.1) (u.side ax n.2) with p|p|p
  · exact xy p
  · exact xz p
  · exact yz p

theorem three_common (x : X.card = 3) (t : Touch X Y) (u : Touch X Z) :
    ∃ a ∈ X, a ∈ Y ∧ a ∈ Z := by
  by_contra! h
  have s : X ⊆ (X \ Y) ∪ (X \ Z) := by
    intro a m
    by_cases y : a ∈ Y
    · exact mem_union_right _ (mem_sdiff.mpr ⟨m,h _ m y⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨m,y⟩)
  have le := (card_le_card s).trans (card_union_le _ _)
  have := t.1
  have := u.1
  omega

theorem two_hit_erase (m : A ∈ d.offers)
    (g : U ∈ A) (h : E ∈ A) (ne : U ≠ E)
    (a : U ⊆ V) (b : E ⊆ V) (p : α) : U ⊆ V.erase p ∨ E ⊆ V.erase p := by
  by_cases t : p ∈ U
  · exact .inr fun z hz => mem_erase.mpr
      ⟨fun eq => disjoint_left.mp (d.matching _ m _ g _ h ne) t (eq ▸ hz), b hz⟩
  exact .inl fun z hz => mem_erase.mpr ⟨fun eq => t (eq ▸ hz),a hz⟩

/-- Among the three matching edges forced in a given option there
is always one retained by deleting an arbitrary point. -/
theorem Deck.fourth_edge (x : d.Force X) (y : d.Force Y) (z : d.Force Z)
    (xy : X ≠ Y) (xz : X ≠ Z) (yz : Y ≠ Z)
    (s : X ⊆ V) (t : Y ⊆ V) (u : Z ⊆ V)
    (a : α) (m : A ∈ d.offers) :
    ∃ e ∈ A, e ⊆ V.erase a ∧ (e ⊆ X ∨ e ⊆ Y ∨ e ⊆ Z) := by
  obtain ⟨L,l,ll⟩ := x.2.2 _ m
  obtain ⟨U,i,ii⟩ := y.2.2 _ m
  obtain ⟨E,j,jj⟩ := z.2.2 _ m
  by_cases h : L = U
  · subst U
    have ne : L ≠ E := by
      rintro rfl
      rcases Deck.two_positions (d.sizes _ m _ l) x y z ll ii jj with p|p|p
      · exact xy p
      · exact xz p
      · exact yz p
    rcases two_hit_erase m l j ne (ll.trans s) (jj.trans u) a with p|p
    · exact ⟨_,l,p,.inl ll⟩
    · exact ⟨_,j,p,.inr (.inr jj)⟩
  rcases two_hit_erase m l i h (ll.trans s) (ii.trans t) a with p|p
  · exact ⟨_,l,p,.inl ll⟩
  · exact ⟨_,i,p,.inr (.inl ii)⟩

end Sauer.Domains
