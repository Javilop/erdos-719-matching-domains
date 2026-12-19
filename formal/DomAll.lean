import DomTail

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

structure Board (α ι : Type*) [DecidableEq α] where
  dom : ι → Deck α
  active : Finset ι
  fam : Family α
  sizes : Uniform 4 fam
  valid : ∀ i ∈ active, ∀ T, (dom i).Option T → T ∈ fam
  apart : ∀ i ∈ active, ∀ j ∈ active, i ≠ j →
    ∀ T, (dom i).Option T → ∀ U, (dom j).Option U → ¬ Touch T U

variable {b : Board α ι} {i j : ι}

def Board.price (b : Board α ι) := b.active.biUnion fun i => (b.dom i).initial
def Board.cost (b : Board α ι) := ∑ i ∈ b.active, (b.dom i).chosen.card
def Board.Left (b : Board α ι) (T : Finset α) :=
  T ∈ b.fam ∧ ∀ X ∈ b.price, ¬X ⊆ T

def Board.Block (b : Board α ι) (i : ι) (T : Finset α) :=
  i ∈ b.active ∧ (b.dom i).Uses T

def Board.Single (b : Board α ι) (i : ι) (T : Finset α) :=
  b.Left T ∧ b.Block i T ∧ ∀ j, b.Block j T → j = i

def Board.Double (b : Board α ι) (T : Finset α) :=
  b.Left T ∧ ∃ i j, b.Block i T ∧ b.Block j T ∧ i ≠ j

def Board.Free (b : Board α ι) (T : Finset α) :=
  b.Left T ∧ ∀ i, ¬b.Block i T

/-- Connectivity of the domain graph, including isolated vertices. -/
inductive Board.Linked (b : Board α ι) : ι → ι → Prop where
| refl (i : ι) : b.Linked i i
| step {i j : ι} {T : Finset α} (e : b.Left T) (u : b.Block i T) (v : b.Block j T) :
    b.Linked i j
| symm {i j : ι} : b.Linked i j → b.Linked j i
| trans {i j l : ι} : b.Linked i j → b.Linked j l → b.Linked i l

structure Board.Separated (b : Board α ι) : Prop where
  local_single : ∀ i T, b.Single i T → ∀ j ∈ b.active, b.Linked i j → i ≠ j →
    ∀ R, (b.dom j).Option R → ¬ Touch T R
  other : ∀ i T, b.Single i T → ∀ j U, b.Single j U → b.Linked i j → ¬ Touch T U →
    ∀ l ∈ b.active, ¬b.Linked i l → ∃ M ∈ (b.dom l).offers,
      ∀ e ∈ M, ¬Touch T ((b.dom l).row e) ∧ ¬Touch U ((b.dom l).row e)

theorem Board.tail (l : b.Left T) (t : b.Block i T) :
    ∃ p ∈ (b.dom i).core, ∃ q ∈ (b.dom i).core, p ≠ q ∧
      T = insert p ((b.dom i).tail T) ∧ (b.dom i).Force ((b.dom i).tail T) ∧ q ∉ T :=
  Deck.Exposed (b.sizes _ l.1) t.2
    (fun _ f => l.2 _ (mem_biUnion.mpr ⟨_,t.1,f⟩))

theorem Board.price_cost (b : Board α ι) :
    Uniform 3 b.price ∧ b.price.card ≤ 2 * b.cost := by
  constructor
  · intro X h
    obtain ⟨i,-,u⟩ := mem_biUnion.mp h
    exact (b.dom i).initial_cost.1 _ u
  unfold cost
  rw [mul_sum]
  exact card_biUnion_le.trans (sum_le_sum fun i _ => (b.dom i).initial_cost.2)

end Sauer.Domains
