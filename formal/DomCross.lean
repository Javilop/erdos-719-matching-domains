import DomPair

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

variable {b : Board α ι} {i j l : ι} {d : Deck α}


theorem triples_touch (r : R.card = 4) (t : T.card = 4) (ne : x ≠ y)
    (nx : x ≠ z) (ny : y ≠ z) (a : x ∈ R) (c : y ∈ R) (e : z ∈ R)
    (f : x ∈ T) (g : y ∈ T) (h : z ∈ T) : Touch R T :=
  touching_face (r.trans t.symm)
    (C := {x,y,z}) (by simp [ne,nx,ny,r])
    (insert_subset a (insert_subset c (singleton_subset_iff.mpr e)))
    (insert_subset f (insert_subset g (singleton_subset_iff.mpr h)))

theorem Board.cannot_block_both
    (pIn : p ∈ (b.dom i).core) (qIn : q ∈ (b.dom i).core) (pq : p ≠ q)
    (u : b.Inc i Y (insert p Y)) (v : b.Inc i Y (insert q Y))
    (l : b.Block j (insert p Y)) (r : b.Block j (insert q Y)) (ne : i ≠ j) : False := by
  obtain ⟨y,hy,k⟩ := u.across l ne
  obtain ⟨a,ma,R,t,yr,ar⟩ := Deck.hits_point u.comm hy
  obtain ⟨A,m,off⟩ := (b.dom j).omitPair (Y.erase y)
  obtain ⟨e,g,pe,h⟩ := Board.edge_tip u.left l hy u.comm.1 k m off
  obtain ⟨f,w,qf,s⟩ := Board.edge_tip v.left r hy u.comm.1 k m off
  have pqy : p ∉ Y := u.comm.out pIn
  have qqy : q ∉ Y := u.comm.out qIn
  have ef : e ≠ f := by
    rintro rfl
    rcases mem_insert.mp (h qf) with eq|t'
    · exact pq eq.symm
    exact qqy (mem_erase.mp t').2
  have sz : (Y.erase y).card = 2 := by rw [card_erase_of_mem hy,u.comm.1]
  have aj := in_union_four _ m sz g w ef h s ma
  have ban {e : Finset α} (eIn : e ∈ A) {x : α}
      (ix : x ∈ (b.dom i).core) (ex : x ∈ e) (ae : a ∈ e) : False := by
    have xo := u.comm.out ix
    have S : (b.dom j).Option ((b.dom j).row e) := ⟨_,m,_,eIn,rfl⟩
    exact b.apart i u.block.1 j l.1 ne _ t _ S
      (triples_touch (x := x) (y := a) (z := y) t.size S.size (fun eq => xo (eq.symm ▸ (mem_erase.mp ma).2))
        (fun eq => xo (eq.symm ▸ hy)) (mem_erase.mp ma).1 (t.core_sub ix) ar yr
        (mem_union_right _ ex) (mem_union_right _ ae) (mem_union_left _ k))
  exact (mem_union.mp aj).elim (ban g pIn pe) (ban w qIn qf)

/-- A second member at a double's position would block both domains.
An option omitting the common pair then contradicts cross-domain
separation. -/
theorem Board.exclusive (sep : b.Separated) (u : b.Inc i Y T)
    (v : b.Inc i Y U) (t : b.Double T) : T = U := by
  obtain ⟨j,l,ne⟩ := t.other u.block
  obtain ⟨R,r,inc⟩ := u.opposite l ne
  have h := touching_face ((b.sizes _ v.left.1).trans r.size.symm)
    (by rw [u.comm.1,b.sizes _ v.left.1]) v.sub inc
  have s : b.Block j U := by
    rcases Board.type_of v.left v.block with a|d
    · exact (sep.local_single i _ a j l.1 (.step u.left u.block l) ne R r h).elim
    exact d.meet l.1 r h
  obtain ⟨p,hp,-,-,-,rfl,-⟩ := u.data
  obtain ⟨q,hq,-,-,-,rfl,-⟩ := v.data
  by_cases eq : p = q
  · rw [eq]
  exact (Board.cannot_block_both hp hq eq u v l s ne).elim

end Sauer.Domains
