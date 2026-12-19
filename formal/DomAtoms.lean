import DomPieces

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

variable {b : Board α ι} {i j l : ι} {d : Deck α}


theorem Board.due_split (b : Board α ι) (C A : Family α) :
    b.due C ⊆ b.due A ∪ b.due (C \ A) := by
  intro T x
  rcases mem_union.mp x with l|r
  · obtain ⟨d,R,h,t⟩ := Board.double_mem.mp l
    by_cases v : R ∈ A
    · exact mem_union_left _ (mem_union_left _ (Board.double_mem.mpr ⟨d,R,v,t⟩))
    exact mem_union_right _ (mem_union_left _
      (Board.double_mem.mpr ⟨d,R,mem_sdiff.mpr ⟨h,v⟩,t⟩))
  obtain ⟨i,Y,h,k⟩ := Board.single_mem.mp r
  obtain ⟨e,m,f,g⟩ := k.edge
  by_cases v : (b.dom i).row e ∈ A
  · exact mem_union_left _ (mem_union_right _
      (Board.single_mem.mpr ⟨_,_,h,⟨k.active,k.force,_,m,f,v⟩⟩))
  exact mem_union_right _ (mem_union_right _ (Board.single_mem.mpr
    ⟨_,_,h,⟨k.active,k.force,_,m,f,mem_sdiff.mpr ⟨g,v⟩⟩⟩))

theorem Board.by_atoms (h : ∀ A, b.Atom A → Pay (b.due A) A.card)
    (s : b.Piece C) : Pay (b.due C) C.card := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases t : b.Atom C
    · exact h C t
    have can : ∃ A ⊆ C, A.Nonempty ∧ b.Piece A ∧ A ≠ C := by
      by_contra! deny
      exact t ⟨s,deny⟩
    obtain ⟨A,a,n,k,ne⟩ := can
    have p := ih _ (Finset.ssubset_iff_subset_ne.mpr ⟨a,ne⟩) k
    have diff : C \ A ⊂ C := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
      intro eq
      obtain ⟨T,t⟩ := n
      have m : T ∈ C \ A := by rw [eq]; exact a t
      exact (mem_sdiff.mp m).2 t
    have q := ih _ diff (s.diff k)
    apply (p.add q).restrict (b.due_split C A)
    rw [card_sdiff_of_subset a]
    have := card_le_card a
    omega

theorem Board.Atom.same (h : b.Atom C) (x : b.Slot C i Y) (z : b.Slot C j Z) :
    b.Linked i j := by
  classical
  let L := C.filter fun R => ∃ k ∈ b.active, b.Linked i k ∧ R ∈ b.chosen k
  have sub : L ⊆ C := filter_subset ..
  have piece : b.Piece L := by
    refine ⟨sub.trans h.rows,?_⟩
    intro D d R r t U u v
    obtain ⟨c,k,a,l,g⟩ := mem_filter.mp r
    obtain ⟨p,m,e⟩ := mem_biUnion.mp u
    have w := d.meet a (Board.main_row g) t
    have q := d.meet m (Board.main_row e) v
    exact mem_filter.mpr ⟨h.closed D d R c t U u v,p,m,
      l.trans (.step d.1 w q),e⟩
  obtain ⟨X,u,e,-⟩ := x.row
  have n : L.Nonempty := ⟨X,mem_filter.mpr ⟨u,i,x.active,.refl i,e⟩⟩
  have same := h.minimal L sub n piece
  obtain ⟨R,r,g,-⟩ := z.row
  have t : R ∈ L := by rwa [same]
  obtain ⟨-,k,m,a,w⟩ := mem_filter.mp t
  rwa [Board.only m z.active w g] at a

end Sauer.Domains
