import DomInc

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

variable {b : Board α ι} {i j l : ι} {d : Deck α}


theorem eq_tip_pair (s : Y.card = 2) (e : E.card = 2) (h : E ⊆ insert p Y)
    (ne : E ≠ Y) : p ∈ E := by
  by_contra v
  have inc : E ⊆ Y := fun x a => (mem_insert.mp (h a)).resolve_left fun b => v (b ▸ a)
  exact ne (eq_of_subset_of_card_le inc (s.trans e.symm).le)

theorem Deck.hits_point (f : d.Force Y) (v : y ∈ Y) :
    ∃ a ∈ Y.erase y, ∃ R, d.Option R ∧ y ∈ R ∧ a ∈ R := by
  obtain ⟨M,m,k⟩ := d.omitPair (Y.erase y)
  obtain ⟨e,u,inc⟩ := f.2.2 _ m
  have sz : (Y.erase y).card = 2 := by rw [card_erase_of_mem v,f.1]
  have c := d.sizes _ m _ u
  have h := eq_tip_pair (p := y) sz c (by rwa [insert_erase v]) (fun eq => k (eq ▸ u))
  obtain ⟨a,w,l⟩ := outside_one sz f.1 (erase_subset ..) inc c
  exact ⟨a,w,d.row e,⟨M,m,e,u,rfl⟩,mem_union_right _ h,mem_union_right _ l⟩

theorem Board.Inc.across (s : b.Inc i Y T) (v : b.Block j T) (ne : i ≠ j) :
    ∃ y ∈ Y, y ∈ (b.dom j).core := by
  obtain ⟨R,⟨M,m,e,u,rfl⟩,inc⟩ := s.opposite v ne
  by_contra! h
  have sub : Y ⊆ e := fun _ g => (mem_union.mp (inc g)).resolve_left (h _ g)
  have f := card_le_card sub
  rw [s.comm.1,(b.dom j).sizes _ m _ u] at f
  omega

theorem Board.edge_tip (w : b.Left (insert p Y)) (h : b.Block j (insert p Y))
    (v : y ∈ Y) (c : Y.card = 3) (z : y ∈ (b.dom j).core)
    (m : A ∈ (b.dom j).offers) (off : Y.erase y ∉ A) :
    ∃ e ∈ A, p ∈ e ∧ e ⊆ insert p (Y.erase y) := by
  obtain ⟨-,-,-,-,-,-,f,-⟩ := Board.tail w h
  obtain ⟨e,u,sub⟩ := f.2.2 _ m
  have sz : (Y.erase y).card = 2 := by rw [card_erase_of_mem v,c]
  have inc : e ⊆ insert p (Y.erase y) := by
    intro a ha
    obtain ⟨x,n⟩ := mem_sdiff.mp (sub ha)
    rcases mem_insert.mp x with rfl|g
    · exact mem_insert_self ..
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun eq => n (eq.symm ▸ z),g⟩)
  exact ⟨e,u,eq_tip_pair sz ((b.dom j).sizes _ m _ u) inc (fun eq => off (eq ▸ u)),inc⟩

theorem in_union_four (d : Deck α) (m : A ∈ d.offers) (s : Y.card = 2)
    (u : U ∈ A) (v : V ∈ A) (ne : U ≠ V)
    (e : U ⊆ insert p Y) (f : V ⊆ insert q Y) : Y ⊆ U ∪ V := by
  have inc : U ∪ V ⊆ insert p (insert q Y) := union_subset
    (e.trans (insert_subset_insert _ (subset_insert ..))) (f.trans (subset_insert ..))
  have le : (insert p (insert q Y)).card ≤ 4 := by
    have := card_insert_le p (insert q Y)
    have := card_insert_le q Y
    omega
  have eq := eq_of_subset_of_card_le inc (by
    rw [card_union_of_disjoint (d.matching _ m _ u _ v ne),
      d.sizes _ m _ u, d.sizes _ m _ v]
    exact le)
  rw [eq]
  exact (subset_insert ..).trans (subset_insert ..)

end Sauer.Domains
