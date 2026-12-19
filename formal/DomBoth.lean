import DomCollision

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

variable {b : Board α ι} {i j l : ι} {d : Deck α}


theorem Board.Entry.keep (u : b.Entry i Y T) (v : b.Entry i Y U) (ne : T ≠ U)
    (out : b.Left V) (x : Touch T V) (z : Touch U V) : Y ⊆ V := by
  obtain ⟨p,hp,q,hq,pq,rfl,rfl⟩ := u.find_tip v ne
  by_contra miss
  obtain ⟨a,ma,mv⟩ := not_subset.mp miss
  have f := u.inc.comm
  have pv := x.keep (mem_insert_of_mem ma) mv (mem_insert_self ..)
    (fun e => f.out hp (e.symm ▸ ma))
  have qv := z.keep (mem_insert_of_mem ma) mv (mem_insert_self ..)
    (fun e => f.out hq (e.symm ▸ ma))
  have inc : (b.dom i).core ⊆ V := by
    intro w h
    rcases Deck.tips hp hq pq h with rfl|rfl
    · exact pv
    exact qv
  obtain ⟨e,g,h⟩ := f.2.2 _ (b.dom i).chosen_mem
  obtain ⟨w,ew,ne⟩ : ∃ w ∈ e, w ≠ a := by
    by_contra! h
    have low := card_le_card (show e ⊆ {a} from fun c l => mem_singleton.mpr (h c l))
    rw [(b.dom i).sizes _ (b.dom i).chosen_mem _ g,card_singleton] at low
    omega
  have pay : (b.dom i).vertexFace w ∈ b.price :=
    mem_biUnion.mpr ⟨_,u.inc.block.1,mem_image.mpr
      ⟨_,mem_biUnion.mpr ⟨e,g,ew⟩,rfl⟩⟩
  exact out.2 _ pay (insert_subset (x.keep (mem_insert_of_mem ma) mv
    (mem_insert_of_mem (h ew)) ne) inc)

/-- If two nonempty lists are cross-touching a single triple
covers both. The initial payment rules out the other alternative. -/
theorem Board.common_ends (a : A.Nonempty) (c : B.Nonempty)
    (g : ∀ T ∈ A, b.Entry i Y T) (h : ∀ U ∈ B, b.Entry j Z U)
    (t : ∀ T ∈ A, ∀ U ∈ B, Touch T U) :
    ∃ W : Finset α, W.card = 3 ∧ (∀ T ∈ A, W ⊆ T) ∧ (∀ U ∈ B, W ⊆ U) := by
  obtain ⟨T,ht⟩ := a
  obtain ⟨U,hu⟩ := c
  by_cases e : ∀ V ∈ A, T = V
  · by_cases f : ∀ W ∈ B, U = W
    · obtain ⟨L,sz,vt,vu⟩ := (t T ht U hu).common (b.sizes _ (g _ ht).inc.left.1)
      exact ⟨L,sz,fun _ v => e _ v ▸ vt,fun _ w => f _ w ▸ vu⟩
    push Not at f
    obtain ⟨W,w,ne⟩ := f
    exact ⟨Z,(h _ hu).inc.comm.1,fun V v => (h _ hu).keep (h _ w) ne
      (g _ v).inc.left (t V v U hu).symm (t V v W w).symm,fun _ v => (h _ v).inc.sub⟩
  push Not at e
  obtain ⟨V,v,ne⟩ := e
  exact ⟨Y,(g _ ht).inc.comm.1,fun _ w => (g _ w).inc.sub,fun W w =>
    (g _ ht).keep (g _ v) ne (h _ w).inc.left (t _ ht W w) (t _ v W w)⟩

end Sauer.Domains
