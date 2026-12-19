import Regions

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a b : α} {F C L A B I : Family α}

/-- A graph is represented by its list of supplied matchings. Its
edges are their union, so there are no unused edges. Repetitions in
the list and isolated vertices have no effect. -/
structure Deck (α : Type*) where
  core : Finset α
  offers : Finset (Family α)
  chosen : Family α
  two : core.card = 2
  chosen_mem : chosen ∈ offers
  positive : 0 < chosen.card
  same : ∀ M ∈ offers, M.card = chosen.card
  sizes : ∀ M ∈ offers, Uniform 2 M
  outside : ∀ M ∈ offers, ∀ e ∈ M, Disjoint core e
  matching : ∀ M ∈ offers, ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f
  change : ∀ M ∈ offers, ∀ e ∈ M, ∃ N ∈ offers, e ∉ N

variable {d : Deck α}

def Deck.Force (d : Deck α) (Y : Finset α) : Prop :=
  Y.card = 3 ∧ Disjoint d.core Y ∧ ∀ M ∈ d.offers, ∃ e ∈ M, e ⊆ Y

theorem Deck.omitPair (d : Deck α) (E : Finset α) : ∃ M ∈ d.offers, E ∉ M := by
  by_cases e : E ∈ d.chosen
  · exact d.change _ d.chosen_mem _ e
  exact ⟨_,d.chosen_mem,e⟩

theorem Deck.unique (m : A ∈ d.offers) (c : Y.card = 3)
    (u : U ∈ A) (v : V ∈ A) (e : U ⊆ Y) (f : V ⊆ Y) : U = V := by
  by_contra ne
  have t := card_le_card (union_subset e f)
  rw [card_union_of_disjoint (d.matching _ m _ u _ v ne),
    d.sizes _ m _ u,d.sizes _ m _ v,c] at t
  omega

theorem Deck.bound (m : A ∈ d.offers) (h : ∀ U ∈ A, U ⊆ X) :
    2 * A.card ≤ X.card := by
  have incl : A.biUnion id ⊆ X := by
    intro a ha
    obtain ⟨U,u,xu⟩ := mem_biUnion.mp ha
    exact h _ u xu
  have eq : (A.biUnion id).card = ∑ U ∈ A, U.card :=
    card_biUnion fun _ u _ v ne => d.matching _ m _ u _ v ne
  have t := card_le_card incl
  rw [eq, sum_congr rfl (fun U u => d.sizes _ m U u),sum_const, smul_eq_mul] at t
  exact (mul_comm _ _).trans_le t

theorem repeat_three {a b c : α} (sz : X.card ≤ 2) (ha : a ∈ X) (hb : b ∈ X)
    (hc : c ∈ X) : a = b ∨ a = c ∨ b = c := by
  by_contra! h
  have inc : ({a,b,c} : Finset α) ⊆ X := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have z := (card_le_card inc).trans sz
  simp [h.1,h.2.1,h.2.2] at z

theorem outside_one (h : X.card = 2) (c : Y.card = 3) (a : X ⊆ Y)
    (b : U ⊆ Y) (u : U.card = 2) :
    ∃ x ∈ X, x ∈ U := by
  by_contra! bad
  have t := card_le_card (union_subset a b)
  rw [card_union_of_disjoint (disjoint_left.mpr bad),h,u,c] at t
  omega

end Sauer.Domains
