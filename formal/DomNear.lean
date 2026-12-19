import DomCross

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

variable {b : Board α ι} {i j l : ι} {d : Deck α}


/-- A face that comes from domain i cannot consist only of outside
points. In particular any marked face on p+Y contains p. -/
theorem Deck.tip_present (f : d.Force Y)
    (u : X ∈ d.faces (insert p Y)) : p ∈ X := by
  obtain ⟨inc,sz,R,h,k⟩ := Deck.face.mp u
  by_contra n
  have sub : X ⊆ Y := fun _ a => (mem_insert.mp (inc a)).resolve_left fun e => n (e ▸ a)
  have eq := eq_of_subset_of_card_le sub (f.1.trans sz.symm).le
  exact Deck.exterior f R h (eq ▸ k)

/-- A single can meet a double in its component only through its
own domain. The common face contains the single's core point. -/
theorem Board.Single.near (u : b.Single i (insert p Y)) (fy : (b.dom i).Force Y)
    (v : b.Double T) (sep : b.Separated)
    (rel : ∀ j, b.Block j T → b.Linked i j)
    (t : Touch (insert p Y) T) : b.Block i T ∧ p ∈ T := by
  obtain ⟨U,sz,c,g⟩ := t.common (b.sizes _ u.1.1)
  obtain ⟨q,j,l,h,k,ne⟩ := v
  have either := mem_powersetCard.mpr ⟨g,sz⟩
  rw [← Board.all_faces q h k ne] at either
  have own {a : ι} (d : b.Block a T) (w : U ∈ (b.dom a).faces T) :
      b.Block i T ∧ p ∈ T := by
    obtain ⟨-,-,R,o,m⟩ := Deck.face.mp w
    have same : i = a := by
      by_contra diff
      exact sep.local_single i _ u _ d.1 (rel _ d) diff _ o
        (touching_face ((b.sizes _ u.1.1).trans o.size.symm)
          (by rw [sz,b.sizes _ u.1.1]) c m)
    subst a
    exact ⟨d,g (Deck.tip_present fy (Deck.face.mpr ⟨c,sz,_,o,m⟩))⟩
  exact (mem_union.mp either).elim (own h) (own k)

theorem Board.Inc.unique_tip (h : b.Inc i Y T)
    (hp : p ∈ (b.dom i).core) (pIn : p ∈ T) : T = insert p Y := by
  obtain ⟨q,-,-,-,-,rfl,f,-⟩ := h.data
  rw [(mem_insert.mp pIn).resolve_right (f.out hp)]

end Sauer.Domains
