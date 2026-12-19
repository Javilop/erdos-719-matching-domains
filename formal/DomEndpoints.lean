import DomRows

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

variable {b : Board α ι} {i j l : ι} {d : Deck α}


theorem Board.Block.inc (h : b.Block i T) (q : b.Left T) :
    b.Inc i ((b.dom i).tail T) T := ⟨q,h,rfl⟩

theorem Board.Inc.paid_at (v : b.Inc i Y T) (s : b.Slot C i Y)
    (r : R ∈ b.chosen i) (t : Touch T R) : R ∈ C := by
  obtain ⟨e,g,rfl⟩ := Board.row_chosen r
  exact s.paid g ((v.meets (b.dom i).chosen_mem g).mp t)

theorem Board.Slot.row (h : b.Slot C i Y) :
    ∃ R ∈ C, R ∈ b.chosen i ∧ ∀ T, b.Inc i Y T → Touch T R := by
  obtain ⟨e,g,k,w⟩ := h.edge
  exact ⟨_,w,mem_image_of_mem _ g,fun _ v => (v.meets (b.dom i).chosen_mem g).mpr k⟩

theorem Board.Block.unique (h : b.Block i T) (q : b.Left T)
    (r : R ∈ b.chosen i) (s : U ∈ b.chosen i) (u : Touch T R) (v : Touch T U) :
    R = U := by
  obtain ⟨e,g,rfl⟩ := Board.row_chosen r
  obtain ⟨f,w,rfl⟩ := Board.row_chosen s
  have t := h.inc q
  have m := (b.dom i).chosen_mem
  rw [Deck.unique m t.comm.1 g w ((t.meets m g).mp u) ((t.meets m w).mp v)]

theorem Board.Double.endpoints (d : b.Double T) (r : R ∈ b.rows)
    (s : U ∈ b.rows) (w : V ∈ b.rows)
    (a : Touch T R) (c : Touch T U) (e : Touch T V) :
    R = U ∨ R = V ∨ U = V := by
  obtain ⟨i,u,h⟩ := mem_biUnion.mp r
  obtain ⟨j,v,k⟩ := mem_biUnion.mp s
  obtain ⟨l,m,t⟩ := mem_biUnion.mp w
  have ri := d.meet u (Board.main_row h) a
  have uj := d.meet v (Board.main_row k) c
  by_cases ne : i = j
  · subst j
    exact .inl (ri.unique d.1 h k a c)
  rcases Board.used d.1 ri uj ne m (Board.main_row t) e with eq|eq
  · subst l
    exact .inr (.inl (ri.unique d.1 h t a e))
  subst l
  exact .inr (.inr (uj.unique d.1 k t c e))

theorem Board.row_all (s : b.Inc i Y T) : b.Slot b.rows i Y :=
  s.slot_of fun _ g _ => mem_biUnion.mpr ⟨_,s.block.1,mem_image_of_mem _ g⟩

end Sauer.Domains
