import DomEndpoints

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

variable {b : Board α ι} {i j l : ι} {d : Deck α}


structure Board.Piece (b : Board α ι) (C : Family α) : Prop where
  rows : C ⊆ b.rows
  closed : ∀ D, b.Double D → ∀ R ∈ C, Touch D R →
    ∀ U ∈ b.rows, Touch D U → U ∈ C

structure Board.Atom (b : Board α ι) (C : Family α) : Prop extends b.Piece C where
  minimal : ∀ A ⊆ C, A.Nonempty → b.Piece A → A = C

open scoped Classical in
def Board.doubles (b : Board α ι) (C : Family α) : Family α :=
  b.fam.filter fun D => b.Double D ∧ ∃ R ∈ C, Touch D R

theorem Board.double_mem : T ∈ b.doubles C ↔ b.Double T ∧ ∃ R ∈ C, Touch T R := by
  classical
  rw [doubles,mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨h.1.1.1,h⟩⟩

theorem Board.double_at (m : T ∈ b.doubles C) : b.Double T := (Board.double_mem.mp m).1

theorem Board.Piece.capture (s : b.Piece C) (t : T ∈ b.doubles C) (r : R ∈ b.rows)
    (tr : Touch T R) : R ∈ C := by
  obtain ⟨w,X,x,g⟩ := Board.double_mem.mp t
  exact s.closed _ w _ x g _ r tr

theorem Board.Piece.stay (s : b.Piece C) (t : T ∈ b.doubles C) (v : b.Block i T) :
    b.Slot C i ((b.dom i).tail T) :=
  (v.inc (Board.double_at t).1).slot_of fun _ m h =>
    s.capture t (mem_biUnion.mpr ⟨_,v.1,mem_image_of_mem _ m⟩) h

theorem Board.Piece.diff (s : b.Piece C) (t : b.Piece A) : b.Piece (C \ A) := by
  refine ⟨sdiff_subset.trans s.rows,?_⟩
  intro D d R r v U u x
  obtain ⟨h,n⟩ := mem_sdiff.mp r
  exact mem_sdiff.mpr ⟨s.closed _ d _ h v _ u x,
    fun a => n (t.closed _ d _ a x _ (s.rows h) v)⟩

open scoped Classical in
def Board.singles (b : Board α ι) (C : Family α) : Family α :=
  b.fam.filter fun T => ∃ i Y, b.Entry i Y T ∧ b.Slot C i Y

theorem Board.single_mem : T ∈ b.singles C ↔ ∃ i Y, b.Entry i Y T ∧ b.Slot C i Y := by
  classical
  rw [singles,mem_filter]
  constructor
  · exact And.right
  rintro ⟨i,Y,h,k⟩
  exact ⟨h.inc.left.1,_,_,h,k⟩

def Board.due (b : Board α ι) (C : Family α) := b.doubles C ∪ b.singles C

theorem Board.Held.due_all (h : b.Held) (m : b.Left T) : T ∈ b.due b.rows := by
  obtain ⟨i,f⟩ := h.blocked m.1
  have t := f.inc m
  have w := Board.row_all t
  rcases Board.type_of m f with s|d
  · exact mem_union_right _ (Board.single_mem.mpr ⟨_,_,⟨t,s⟩,w⟩)
  obtain ⟨R,r,-,g⟩ := w.row
  exact mem_union_left _ (Board.double_mem.mpr ⟨d,_,r,g _ t⟩)

end Sauer.Domains
