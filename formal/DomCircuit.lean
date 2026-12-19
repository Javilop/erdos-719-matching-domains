import DomFourth

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a b : α} {F C L A B I : Family α}

variable {d : Deck α}

/-- Section 7 without a case split on the matching. Three different
pairwise touching forcing triples form three faces of a four-set.
The fourth face is forced too. Every option uses an edge of that
face already assigned to one of the first three. -/
theorem Deck.fourth (x : d.Force X) (y : d.Force Y) (z : d.Force Z)
    (xy : X ≠ Y) (xz : X ≠ Z) (yz : Y ≠ Z)
    (t : Touch X Y) (u : Touch X Z) (v : Touch Y Z) :
    ∃ W, d.Force W ∧ W ≠ X ∧ W ≠ Y ∧ W ≠ Z ∧
      Touch W X ∧ Touch W Y ∧ Touch W Z ∧
      ∃ e ∈ d.chosen, e ⊆ W ∧ (e ⊆ X ∨ e ⊆ Y ∨ e ⊆ Z) := by
  obtain ⟨a,ax,ay,az⟩ := three_common x.1 t u
  let V := Y ∪ Z
  let W := V.erase a
  have iv : X ⊆ V := Deck.tetrahedron x y z xy xz yz t u
  have cv : V.card = 4 := union_three y.1 z.1 v yz
  have cw : W.card = 3 := by
    unfold W
    rw [card_erase_of_mem (iv ax),cv]
  have iw : W ⊆ V := erase_subset ..
  have na : a ∉ W := fun h => (mem_erase.mp h).1 rfl
  have hit {A : Family α} (m : A ∈ d.offers) := Deck.fourth_edge x y z xy xz yz iv subset_union_left subset_union_right a m
  have f : d.Force W := by
    refine ⟨cw,?_,?_⟩
    · exact Disjoint.mono_right iw (disjoint_union_right.mpr ⟨y.2.1,z.2.1⟩)
    · intro M m
      obtain ⟨e,g,h,-⟩ := hit m
      exact ⟨e,g,h⟩
  exact ⟨W,f,fun b => na (b.symm ▸ ax),fun b => na (b.symm ▸ ay),
    fun b => na (b.symm ▸ az), touch_inside_four cv cw x.1 iw iv,
    touch_inside_four cv cw y.1 iw subset_union_left,
    touch_inside_four cv cw z.1 iw subset_union_right,hit d.chosen_mem⟩

theorem insert_touch (t : Touch X Y) (p : α) : Touch (insert p X) (insert p Y) := by
  have a : insert p X \ insert p Y ⊆ X \ Y := by
    intro x h
    obtain ⟨u,n⟩ := mem_sdiff.mp h
    rcases mem_insert.mp u with rfl|u
    · exact (n (mem_insert_self ..)).elim
    exact mem_sdiff.mpr ⟨u,fun b => n (mem_insert_of_mem b)⟩
  have b : insert p Y \ insert p X ⊆ Y \ X := by
    intro y h
    obtain ⟨u,n⟩ := mem_sdiff.mp h
    rcases mem_insert.mp u with rfl|u
    · exact (n (mem_insert_self ..)).elim
    exact mem_sdiff.mpr ⟨u,fun g => n (mem_insert_of_mem g)⟩
  exact ⟨(card_le_card a).trans t.1,(card_le_card b).trans t.2⟩

theorem remove_tip (t : Touch (insert p X) (insert p Y))
    (nx : p ∉ X) (ny : p ∉ Y) : Touch X Y := by
  have a : X \ Y ⊆ insert p X \ insert p Y := by
    intro x h
    obtain ⟨u,n⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_insert_of_mem u,fun b =>
      (mem_insert.mp b).elim (fun e => nx (e ▸ u)) n⟩
  have b : Y \ X ⊆ insert p Y \ insert p X := by
    intro y h
    obtain ⟨u,n⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_insert_of_mem u,fun g =>
      (mem_insert.mp g).elim (fun e => ny (e ▸ u)) n⟩
  exact ⟨(card_le_card a).trans t.1,(card_le_card b).trans t.2⟩

end Sauer.Domains
