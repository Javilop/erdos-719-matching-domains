import DomLiteral

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains.Paper
variable {α ι : Type*} [DecidableEq α] [Fintype ι]
variable {F C L A B : Family α} {K V : ι → Finset α} {G M : ι → Family α}
variable {O : ι → List (Family α)} {k : ι → ℕ}
variable {i j l : ι} {T U E D X Y : Finset α}

/- Section 2 directly on a family F, cores K, graph vertex sets V and edge sets G,
   lists O of matchings of specified sizes k, and initial matchings M.
   Finiteness of the index type allows the empty collection of domains.
   List repetitions and isolated graph vertices are allowed. -/

def shares (T U : Finset α) : Prop :=
  ∃ D : Finset α, D.card = 3 ∧ D ⊆ T ∧ D ⊆ U

def residual (F : Family α) (K : ι → Finset α) (M : ι → Family α) (T : Finset α) : Prop :=
  T ∈ F ∧ ∀ i, ∀ e ∈ M i, ∀ v ∈ e, ¬insert v (K i) ⊆ T

def blocks (K : ι → Finset α) (O : ι → List (Family α)) (T : Finset α) (i : ι) : Prop :=
  ∀ A ∈ O i, ∃ e ∈ A, shares T (K i ∪ e)

def single (F : Family α) (K : ι → Finset α) (O : ι → List (Family α))
    (M : ι → Family α) (T : Finset α) (i : ι) : Prop :=
  residual F K M T ∧ blocks K O T i ∧ ∀ j, blocks K O T j → j = i

/-- Edges of the graph of domains come from residual members blocking
    exactly two distinct domains. -/
def adjacent (F : Family α) (K : ι → Finset α) (O : ι → List (Family α))
    (M : ι → Family α) (i j : ι) : Prop :=
  i ≠ j ∧ ∃ T, residual F K M T ∧ ∀ l, blocks K O T l ↔ l = i ∨ l = j

def connected (F : Family α) (K : ι → Finset α) (O : ι → List (Family α))
    (M : ι → Family α) : ι → ι → Prop :=
  Relation.ReflTransGen (adjacent F K O M)

/-- The two clauses of the separation condition, using paths in the graph
    of domains and possible rows associated to graph edges. -/
def separation (F : Family α) (K : ι → Finset α) (G : ι → Family α)
    (O : ι → List (Family α)) (M : ι → Family α) : Prop :=
  (∀ T i, single F K O M T i → ∀ j, connected F K O M i j → i ≠ j →
    ∀ e ∈ G j, ¬shares T (K j ∪ e)) ∧
  (∀ T i, single F K O M T i → ∀ U j, single F K O M U j →
    connected F K O M i j → ¬shares T U → ∀ l, ¬connected F K O M i l →
    ∃ B ∈ O l, ∀ e ∈ B, ¬shares T (K l ∪ e) ∧ ¬shares U (K l ∪ e))

/-- The first paragraph of Section 2. A simple graph is a finite
    vertex set and a finite set of two-element subsets. -/
structure Data (F : Family α) (K V : ι → Finset α) (G : ι → Family α)
    (O : ι → List (Family α)) (M : ι → Family α) (k : ι → ℕ) : Prop where
  sizes : ∀ T ∈ F, T.card = 4
  pair : ∀ i, (K i).card = 2
  away : ∀ i, Disjoint (K i) (V i)
  graph : ∀ i, ∀ e ∈ G i, e.card = 2 ∧ e ⊆ V i
  positive : ∀ i, 0 < k i
  picked : ∀ i, M i ∈ O i
  listed : ∀ i, ∀ A ∈ O i, A ⊆ G i ∧ A.card = k i ∧
    ∀ e ∈ A, ∀ f ∈ A, e ≠ f → Disjoint e f
  change : ∀ i, ∀ e ∈ G i, (∃ A ∈ O i, e ∈ A) ∧ ∃ B ∈ O i, e ∉ B
  valid : ∀ i, ∀ e ∈ G i, K i ∪ e ∈ F
  apart : ∀ i j, i ≠ j → ∀ e ∈ G i, ∀ f ∈ G j, ¬shares (K i ∪ e) (K j ∪ f)

end Sauer.Domains.Paper
