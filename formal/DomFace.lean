import DomAll

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

variable {b : Board α ι} {i j l : ι} {d : Deck α}


open scoped Classical in
def Deck.faces (d : Deck α) (T : Finset α) :=
  (T.powersetCard 3).filter fun X => ∃ R, d.Option R ∧ X ⊆ R

theorem Deck.face : X ∈ d.faces T ↔ X ⊆ T ∧ X.card = 3 ∧ ∃ R, d.Option R ∧ X ⊆ R := by
  classical
  rw [faces,mem_filter,mem_powersetCard,and_assoc]

theorem Deck.mark (f : d.Force Y) (hp : p ∈ d.core) (m : A ∈ d.offers)
    (e : E ∈ A) (s : E ⊆ Y) : insert p E ∈ d.faces (insert p Y) :=
  Deck.face.mpr ⟨insert_subset_insert p s,by rw [card_insert_of_notMem
    (fun h => f.out hp (s h)),d.sizes _ m _ e], _,⟨_,m,_,e,rfl⟩,
    insert_subset (mem_union_left _ hp) subset_union_right⟩

theorem Deck.at_least (f : d.Force Y) (hp : p ∈ d.core) :
    2 ≤ (d.faces (insert p Y)).card := by
  obtain ⟨e,g,h⟩ := f.2.2 _ d.chosen_mem
  obtain ⟨M,m,off⟩ := d.change _ d.chosen_mem _ g
  obtain ⟨a,u,v⟩ := f.2.2 _ m
  have ne : insert p e ≠ insert p a := by
    intro eq
    have q := congrArg (fun E : Finset α => E.erase p) eq
    have en : p ∉ e := fun l => f.out hp (h l)
    have an : p ∉ a := fun l => f.out hp (v l)
    simp [en,an] at q
    exact off (q.symm ▸ u)
  have both : ({insert p e,insert p a} : Family α) ⊆ d.faces (insert p Y) :=
    insert_subset (Deck.mark f hp d.chosen_mem g h)
      (singleton_subset_iff.mpr (Deck.mark f hp m u v))
  simpa [ne] using card_le_card both

theorem Board.two_faces (q : b.Left T) (h : b.Block i T) :
    2 ≤ ((b.dom i).faces T).card := by
  obtain ⟨p,hp,_,_,_,eq,f,-⟩ := Board.tail q h
  have hi := Deck.at_least f hp
  rwa [← eq] at hi

theorem Board.face_disjoint (u : i ∈ b.active) (v : j ∈ b.active) (ne : i ≠ j)
    (T : Finset α) : Disjoint ((b.dom i).faces T) ((b.dom j).faces T) := by
  refine disjoint_left.mpr ?_
  intro X iX jX
  obtain ⟨-,k,P,hp,a⟩ := Deck.face.mp iX
  obtain ⟨-,-,Q,hq,c⟩ := Deck.face.mp jX
  exact b.apart i u j v ne _ hp _ hq
    (touching_face (hp.size.trans hq.size.symm) (by rw [k,hp.size]) a c)

end Sauer.Domains
