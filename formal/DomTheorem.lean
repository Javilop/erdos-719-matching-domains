import DomTransition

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


/-- The remaining one-payment budget per chosen row suffices. -/
theorem Board.Atom.cover (h : b.Atom C) (sep : b.Separated) (max : b.Held) :
    Pay (b.due C) C.card := by
  have n := h.count
  have k := h.end_count sep
  by_cases small : (b.doubles C).card + (b.ends C).card ≤ C.card
  · have u : Uniform 4 (b.doubles C) := fun _ g => b.sizes _ (Board.double_at g).1.1
    exact ((pay_all u).add (Board.end_pay sep C)).restrict Subset.rfl small
  have two : (b.ends C).card = 2 := by omega
  obtain ⟨⟨i,Y⟩,⟨j,Z⟩,-,e⟩ := card_eq_two.mp two
  have t := h.path sep e
  have p := t.pay (b.roster i Y) (b.roster j Z)
    (fun s _ a _ c => h.cross_touch sep max t.left t.right s a c)
  exact p.restrict (Board.path_sub sep e) (by omega)

theorem Board.Held.cover (max : b.Held) (sep : b.Separated) : Pay b.fam (3 * b.cost) := by
  have s : b.Piece b.rows := ⟨Subset.rfl,fun _ _ _ _ _ _ v _ => v⟩
  have p := Board.by_atoms (fun _ x => x.cover sep max) s
  have q : ∀ T ∈ b.fam \ b.due b.rows, ∃ U ∈ b.price, U ⊆ T := by
    intro T t
    obtain ⟨u,n⟩ := mem_sdiff.mp t
    by_contra! deny
    exact n (max.due_all ⟨u,deny⟩)
  have f : Pay (b.fam \ b.due b.rows) (2 * b.cost) :=
    ⟨_,b.price_cost.1,b.price_cost.2,q⟩
  apply (p.add f).restrict _ (by rw [b.plan.2.2];omega)
  intro T t
  by_cases w : T ∈ b.due b.rows
  · exact mem_union_left _ w
  exact mem_union_right _ (mem_sdiff.mpr ⟨t,w⟩)

/-- Exact size m+1, even if a larger packing was supplied. -/
theorem Board.gain (h : ¬b.Held) : ∃ M ⊆ b.fam, Packed M ∧ M.card = b.cost + 1 := by
  unfold Held at h
  push Not at h
  obtain ⟨P,u,v,n⟩ := h
  obtain ⟨M,k,w⟩ := le_card_iff_exists_subset_card.mp (show b.cost + 1 ≤ P.card by omega)
  exact ⟨M,k.trans u,fun _ x _ y => v _ (k x) _ (k y),w⟩

theorem Board.Free.gain (h : b.Free T) :
    ∃ M ⊆ b.fam, Packed M ∧ M.card = b.cost + 1 := by
  apply Board.gain
  intro max
  obtain ⟨i,u⟩ := max.blocked h.1.1
  exact h.2 i u

/-- Mathematical alternative of section 3. No maximality of the
listed options or even of their union is assumed. -/
theorem matching_domains (h : b.Separated) :
    (∃ M ⊆ b.fam, Packed M ∧ M.card = b.cost + 1) ∨
    (∃ L : Family α, Uniform 3 L ∧ L.card ≤ 3*b.cost ∧ Covers b.fam L) := by
  by_cases m : b.Held
  · exact .inr (m.cover h)
  exact .inl (Board.gain m)

/-- The formulation in which separation is checked only when every
residual member blocks at least one domain. -/
theorem alternative (b : Board α ι)
    (h : (∀ T, b.Left T → ∃ i, b.Block i T) → b.Separated) :
    (∃ M ⊆ b.fam, Packed M ∧ M.card = b.cost + 1) ∨ Pay b.fam (3*b.cost) := by
  by_cases m : b.Held
  · exact .inr (m.cover (h (fun _ u => m.blocked u.1)))
  exact .inl (Board.gain m)

end Sauer.Domains
