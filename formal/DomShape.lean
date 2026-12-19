import DomSeats

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

variable {b : Board α ι} {i j l : ι} {d : Deck α}

open scoped Classical
variable {r s : ι × Finset α}


def Board.list (b : Board α ι) (i : ι) (Y : Finset α) :=
  b.fam.filter fun T => b.Entry i Y T

theorem Board.list_iff : T ∈ b.list i Y ↔ b.Entry i Y T := by
  rw [list,mem_filter]
  exact ⟨And.right,fun x => ⟨x.inc.left.1,x⟩⟩

theorem Board.roster (b : Board α ι) (i : ι) (Y : Finset α) :
    b.Roster (b.list i Y) i Y := fun _ h => Board.list_iff.mp h

theorem Board.Atom.path (s : b.Atom C) (h : b.Separated)
    (e : b.ends C = {(i,Y),(j,Z)}) :
    b.Path (b.doubles C) C i Y j Z := by
  have a : b.Slot C i Y := Board.slot_end
    (show (i,Y) ∈ b.ends C from by rw [e]; exact mem_insert_self ..)
  have c : b.Slot C j Z := Board.slot_end
    (show (j,Z) ∈ b.ends C from by rw [e]; exact mem_insert_of_mem (mem_singleton_self _))
  refine ⟨h,fun _ m => Board.double_at m,fun _ m _ f => s.same a (s.stay m f),
    fun _ m _ f => s.same c (s.stay m f),a,c,fun _ m _ f => s.stay m f,?_⟩
  intro W w wy wz
  have u : (i,W) ∈ b.taken C := by
    by_contra v
    have d : (i,W) ∈ b.ends C := mem_sdiff.mpr ⟨Board.contains_slot.mpr w,v⟩
    rw [e] at d
    rcases mem_insert.mp d with eq|eq
    · exact wy (congrArg Prod.snd eq)
    exact wz (congrArg Prod.snd (mem_singleton.mp eq))
  exact Board.taken_iff.mp u

theorem Board.path_sub (h : b.Separated) (e : b.ends C = {(i,Y),(j,Z)}) :
    b.due C ⊆ b.doubles C ∪ b.list i Y ∪ b.list j Z := by
  intro D d
  rcases mem_union.mp d with g|g
  · exact mem_union_left _ (mem_union_left _ g)
  obtain ⟨l,X,u,v⟩ := Board.single_mem.mp g
  have a := u.assigned h v
  rw [e] at a
  rcases mem_insert.mp a with c|c
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj c
    exact mem_union_left _ (mem_union_right _ (Board.list_iff.mpr u))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_singleton.mp c)
  exact mem_union_right _ (Board.list_iff.mpr u)

theorem Board.end_pay (h : b.Separated) (C : Family α) :
    Pay (b.singles C) (b.ends C).card := by
  refine ⟨(b.ends C).image Prod.snd,?_,card_image_le,?_⟩
  · intro U u
    obtain ⟨p,m,rfl⟩ := mem_image.mp u
    exact (Board.slot_end m).force.1
  intro T t
  obtain ⟨l,X,u,v⟩ := Board.single_mem.mp t
  exact ⟨_,mem_image_of_mem Prod.snd (u.assigned h v),u.inc.sub⟩

end Sauer.Domains
