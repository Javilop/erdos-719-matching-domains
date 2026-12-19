import DomRawPack

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains.Paper
variable {α ι : Type*} [DecidableEq α] [Fintype ι]
variable {F C L A B : Family α} {K V : ι → Finset α} {G M : ι → Family α}
variable {O : ι → List (Family α)} {k : ι → ℕ}
variable {i j l : ι} {T U E D X Y : Finset α}

/-- Section 3 on the literal data of Section 2, including both branches,
    without a maximality hypothesis. The final clause is the corollary
    for maximum packing size. No algorithmic time bound is asserted here. -/
theorem matching_domains_on_graphs
    (F : Family α) (K V : ι → Finset α) (G : ι → Family α)
    (O : ι → List (Family α)) (M : ι → Family α) (k : ι → ℕ)
    (sizes : ∀ T ∈ F, T.card = 4)
    (pair : ∀ i, (K i).card = 2)
    (away : ∀ i, Disjoint (K i) (V i))
    (graph : ∀ i, ∀ e ∈ G i, e.card = 2 ∧ e ⊆ V i)
    (positive : ∀ i, 0 < k i)
    (picked : ∀ i, M i ∈ O i)
    (listed : ∀ i, ∀ A ∈ O i, A ⊆ G i ∧ A.card = k i ∧
      ∀ e ∈ A, ∀ f ∈ A, e ≠ f → Disjoint e f)
    (change : ∀ i, ∀ e ∈ G i, (∃ A ∈ O i, e ∈ A) ∧ ∃ B ∈ O i, e ∉ B)
    (valid : ∀ i, ∀ e ∈ G i, K i ∪ e ∈ F)
    (apart : ∀ i j, i ≠ j → ∀ e ∈ G i, ∀ f ∈ G j, ¬shares (K i ∪ e) (K j ∪ f)) :
    (∀ T, residual F K M T → (∀ i, ¬blocks K O T i) →
      ∃ P ⊆ F, P.card = (∑ i, k i) + 1 ∧
      ∀ U ∈ P, ∀ V ∈ P, U ≠ V → ∀ X : Finset α, X.card = 3 → X ⊆ U → ¬X ⊆ V) ∧
    (((∀ T, residual F K M T → ∃ i, blocks K O T i) → separation F K G O M) →
     (∃ P ⊆ F, P.card = (∑ i, k i) + 1 ∧
      ∀ U ∈ P, ∀ V ∈ P, U ≠ V → ∀ X : Finset α, X.card = 3 → X ⊆ U → ¬X ⊆ V) ∨
     (∃ C : Family α,
      (∀ X ∈ C, X.card = 3) ∧ C.card ≤ 3 * (∑ i, k i) ∧
      ∀ T ∈ F, ∃ X ∈ C, X ⊆ T)) ∧
    (separation F K G O M → (∀ P ⊆ F, (∀ U ∈ P, ∀ V ∈ P, U ≠ V → ¬shares U V) → P.card ≤ ∑ i, k i) →
      ∃ C : Family α,
      (∀ X ∈ C, X.card = 3) ∧ C.card ≤ 3 * (∑ i, k i) ∧
      ∀ T ∈ F, ∃ X ∈ C, X ⊆ T) := by
  have d : Data F K V G O M k :=
    ⟨sizes,pair,away,graph,positive,picked,listed,change,valid,apart⟩
  exact ⟨fun _ => d.free,d.alternative,d.cover⟩

end Sauer.Domains.Paper
