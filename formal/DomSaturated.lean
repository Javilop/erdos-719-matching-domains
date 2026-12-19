import DomFace

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

variable {b : Board α ι} {i j l : ι} {d : Deck α}


theorem Board.all_faces (q : b.Left T) (u : b.Block i T) (v : b.Block j T)
    (ne : i ≠ j) : (b.dom i).faces T ∪ (b.dom j).faces T = T.powersetCard 3 := by
  apply eq_of_subset_of_card_le
  · intro X h
    rcases mem_union.mp h with l|r
    · obtain ⟨inc,c,-⟩ := Deck.face.mp l
      exact mem_powersetCard.mpr ⟨inc,c⟩
    obtain ⟨inc,c,-⟩ := Deck.face.mp r
    exact mem_powersetCard.mpr ⟨inc,c⟩
  rw [card_powersetCard,b.sizes _ q.1,card_union_of_disjoint
    (Board.face_disjoint u.1 v.1 ne T)]
  have l := Board.two_faces q u
  have r := Board.two_faces q v
  change 4 ≤ _
  omega

theorem Board.used (q : b.Left T) (u : b.Block i T) (v : b.Block j T)
    (ne : i ≠ j) (m : l ∈ b.active) (s : (b.dom l).Option R)
    (touch : Touch T R) : l = i ∨ l = j := by
  obtain ⟨U,sz,a,c⟩ := touch.common (b.sizes _ q.1)
  have f : U ∈ (b.dom l).faces T := Deck.face.mpr ⟨a,sz,R,s,c⟩
  have both := mem_powersetCard.mpr ⟨a,sz⟩
  rw [← Board.all_faces q u v ne] at both
  by_contra! h
  rcases mem_union.mp both with l'|r'
  · exact disjoint_left.mp (Board.face_disjoint m u.1 h.1 _) f l'
  exact disjoint_left.mp (Board.face_disjoint m v.1 h.2 _) f r'

theorem Board.Double.other (s : b.Double T) (_h : b.Block i T) :
    ∃ j, b.Block j T ∧ i ≠ j := by
  obtain ⟨-,l,j,u,v,ne⟩ := s
  by_cases t : i = l
  · exact ⟨_,v,t ▸ ne⟩
  exact ⟨_,u,t⟩

theorem Board.Double.meet (s : b.Double T) (m : i ∈ b.active)
    (r : (b.dom i).Option R) (h : Touch T R) : b.Block i T := by
  obtain ⟨q,j,l,u,v,ne⟩ := s
  rcases Board.used q u v ne m r h with rfl|rfl
  · exact u
  exact v

theorem Board.type_of (q : b.Left T) (h : b.Block i T) :
    b.Single i T ∨ b.Double T := by
  by_cases p : ∀ j, b.Block j T → j = i
  · exact .inl ⟨q,h,p⟩
  push Not at p
  obtain ⟨j,hj,ne⟩ := p
  exact .inr ⟨q,i,j,h,hj,ne.symm⟩

theorem Board.Double.not_single (s : b.Double T) (h : b.Single i T) : False := by
  obtain ⟨j,v,ne⟩ := s.other h.2.1
  exact ne (h.2.2 _ v).symm

end Sauer.Domains
