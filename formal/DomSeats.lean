import DomSlots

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


def Board.ports (b : Board α ι) (D : Finset α) :=
  (b.slots b.rows).filter fun r => b.Inc r.1 r.2 D

def Board.taken (b : Board α ι) (C : Family α) :=
  (b.doubles C).biUnion b.ports

def Board.ends (b : Board α ι) (C : Family α) := b.slots C \ b.taken C

theorem Board.port : r ∈ b.ports T ↔ b.Inc r.1 r.2 T := by
  rw [ports,mem_filter]
  exact ⟨And.right,fun p => ⟨Board.in_slots.mpr (Board.row_all p),p⟩⟩

theorem Board.Double.ports_two (h : b.Double T) : 2 ≤ (b.ports T).card := by
  obtain ⟨q,i,j,u,v,ne⟩ := h
  exact one_lt_card.mpr
    ⟨(i,_),Board.port.mpr (u.inc q),(j,_),Board.port.mpr (v.inc q),
      fun e => ne (congrArg Prod.fst e)⟩

theorem Board.taken_iff : r ∈ b.taken C ↔ ∃ D ∈ b.doubles C, b.Inc r.1 r.2 D := by
  simp only [taken,mem_biUnion,Board.port]

theorem Board.Piece.contained (h : b.Piece C) : b.taken C ⊆ b.slots C := by
  intro r m
  obtain ⟨D,g,v⟩ := Board.taken_iff.mp m
  have t := h.stay g v.block
  rw [v.tail_eq] at t
  exact Board.in_slots.mpr t

theorem Board.taken_count (h : b.Separated) (C : Family α) :
    2 * (b.doubles C).card ≤ (b.taken C).card := by
  have dis : ∀ D ∈ b.doubles C, ∀ T ∈ b.doubles C, D ≠ T →
      Disjoint (b.ports D) (b.ports T) := by
    intro D d T _ ne
    exact disjoint_left.mpr fun _ l r => ne (Board.exclusive h
      (Board.port.mp l) (Board.port.mp r) (Board.double_at d))
  unfold taken
  rw [card_biUnion (fun D d T t n => dis D d T t n)]
  have k := sum_le_sum (s := b.doubles C) fun _ m => (Board.double_at m).ports_two
  rwa [sum_const,smul_eq_mul,mul_comm] at k

theorem Board.Piece.end_count (h : b.Piece C) (sep : b.Separated) :
    2 * (b.doubles C).card + (b.ends C).card ≤ 2 * C.card := by
  have x := b.slot_count C
  have y := Board.taken_count sep C
  have z := card_le_card h.contained
  rw [ends, card_sdiff_of_subset h.contained]
  omega

theorem Board.slot_end (s : r ∈ b.ends C) : b.Slot C r.1 r.2 :=
  Board.in_slots.mp (mem_sdiff.mp s).1

theorem Board.Entry.assigned (a : b.Entry i Y T) (sep : b.Separated)
    (s : b.Slot C i Y) : (i,Y) ∈ b.ends C := by
  refine mem_sdiff.mpr ⟨Board.contains_slot.mpr s,?_⟩
  intro m
  obtain ⟨D,g,w⟩ := Board.taken_iff.mp m
  have d := Board.double_at g
  have eq := Board.exclusive sep w a.inc d
  exact (eq ▸ d : b.Double T).not_single a.single

end Sauer.Domains
