import DomShape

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


def Board.charge (b : Board α ι) (C : Family α) (j : ι) :=
  (b.chosen j ∩ C).card

theorem Board.Piece.total (h : b.Piece C) :
    (∑ l ∈ b.active, b.charge C l) = C.card := by
  let L := fun i => b.chosen i ∩ C
  have eq : b.active.biUnion L = C := by
    refine Subset.antisymm ?_ ?_
    · intro R r
      obtain ⟨i,-,v⟩ := mem_biUnion.mp r
      exact (mem_inter.mp v).2
    intro R r
    obtain ⟨i,u,v⟩ := mem_biUnion.mp (h.rows r)
    exact mem_biUnion.mpr ⟨i,u,mem_inter.mpr ⟨v,r⟩⟩
  have d : Set.PairwiseDisjoint b.active L := by
    intro i u j v ne
    exact disjoint_left.mpr fun _ x y => ne
      (Board.only u v (mem_inter.mp x).1 (mem_inter.mp y).1)
  exact (card_biUnion d).symm.trans (congrArg Finset.card eq)

theorem Board.room (b : Board α ι) (C : Family α) (l : ι) :
    b.weight l ≤ (b.chosen l \ C).card + b.charge C l := by
  unfold charge
  rw [card_sdiff_add_card_inter]
  exact (Deck.lift_size (b.dom l).chosen_mem).ge

theorem Board.Entry.away (h : b.Entry i Y T)
    (sep : b.Separated) (s : b.Slot C i Y) (v : l ∈ b.active) (t : b.Linked i l)
    (m : R ∈ b.chosen l \ C) : ¬Touch R T := by
  obtain ⟨u,n⟩ := mem_sdiff.mp m
  by_cases eq : i = l
  · subst l
    exact fun hit => n (h.inc.paid_at s u hit.symm)
  exact fun hit => sep.local_single i T h.single _ v t eq _ (Board.main_row u) hit.symm

theorem Board.Atom.remote (h : b.Atom C) (a : b.Slot C i Y)
    (v : l ∈ b.active) (out : ¬b.Linked i l) (r : (b.dom l).Option R)
    (d : T ∈ b.doubles C) : ¬Touch R T :=
  fun hit => out (h.same a (h.stay d ((Board.double_at d).meet v r hit.symm)))

end Sauer.Domains
