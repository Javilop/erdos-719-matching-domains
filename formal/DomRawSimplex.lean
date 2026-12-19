import DomRawLiteral

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains.Paper
variable {α ι : Type*} [DecidableEq α] [Fintype ι]
variable {F C L A B : Family α} {K V : ι → Finset α} {G M : ι → Family α}
variable {O : ι → List (Family α)} {k : ι → ℕ}
variable {i j l : ι} {T U E D X Y : Finset α}

/-- The immediate sufficient test at the end of Section 2, checked directly
    on the residual members of the graph data. -/
theorem Data.sufficient (d : Data F K V G O M k)
    (test : ∀ T, residual F K M T → ∀ i, ∀ e ∈ G i, shares T (K i ∪ e) →
      Paper.blocks K O T i) : separation F K G O M := by
  apply d.separation_iff.mp
  apply Board.strong_test
  intro T x i _ S y t
  obtain ⟨e,h,rfl⟩ := d.rows.mp y
  exact ((d.blocks x.1).mpr (test T (d.remains.mp x) i e h ((d.friends x.1 h).mp t))).2

/-- Literal maximum-size hypothesis, equivalent to maximality of the initial
    packing in the sense of cardinality. -/
theorem Data.maximum_iff (d : Data F K V G O M k) :
    MaximalSize F d.board.rows ↔ (∀ P ⊆ F, (∀ U ∈ P, ∀ V ∈ P, U ≠ V → ¬shares U V) → P.card ≤ ∑ i, k i) := by
  obtain ⟨l,w,q⟩ := d.board.plan
  rw [d.total] at q
  constructor
  · intro h P v p
    rw [←q]
    apply h.2.2 _ v
    intro U u V r t
    by_contra n
    exact p U u V r n ((shared_face (d.sizes _ (v u)) (d.sizes _ (v r))).mp t)
  intro h
  refine ⟨l,w,?_⟩
  rw [q]
  intro P v p
  apply h _ v
  exact fun U u V r n t => n (p U u V r
    ((shared_face (d.sizes _ (v u)) (d.sizes _ (v r))).mpr t))

/-- The tetrahedron application of Section 9 for the graph data. -/
theorem erdos_719_on_graphs
    (n : ℕ) (H : Family (Fin n)) (h : H.IsUniform 3)
    (K V : ι → Finset (Fin n)) (G : ι → Family (Fin n))
    (O : ι → List (Family (Fin n))) (M : ι → Family (Fin n)) (k : ι → ℕ)
    (pair : ∀ i, (K i).card = 2)
    (away : ∀ i, Disjoint (K i) (V i))
    (graph : ∀ i, ∀ e ∈ G i, e.card = 2 ∧ e ⊆ V i)
    (positive : ∀ i, 0 < k i)
    (picked : ∀ i, M i ∈ O i)
    (listed : ∀ i, ∀ A ∈ O i, A ⊆ G i ∧ A.card = k i ∧
      ∀ e ∈ A, ∀ f ∈ A, e ≠ f → Disjoint e f)
    (change : ∀ i, ∀ e ∈ G i, (∃ A ∈ O i, e ∈ A) ∧ ∃ B ∈ O i, e ∉ B)
    (valid : ∀ i, ∀ e ∈ G i, K i ∪ e ∈ simplices H 3)
    (apart : ∀ i j, i ≠ j → ∀ e ∈ G i, ∀ f ∈ G j, ¬shares (K i ∪ e) (K j ∪ f))
    (s : separation (simplices H 3) K G O M)
    (m : ∀ P ⊆ simplices H 3, (∀ U ∈ P, ∀ V ∈ P, U ≠ V → ¬shares U V) → P.card ≤ ∑ i, k i) :
    ∃ D : Family (Fin n), H.IsCompleteHypergraphDecomposition 3 D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n 3 4 := by
  have d : Data (simplices H 3) K V G O M k :=
    ⟨fun _ j => (simplex.mp j).1,pair,away,graph,positive,picked,listed,change,valid,apart⟩
  obtain ⟨C,c,q,z⟩ := d.cover s m
  have a := d.maximum_iff.mpr m
  obtain ⟨D,v,e⟩ := partition_of_packing h a.1 a.2.1
  refine ⟨D,v,?_⟩
  have b := d.board.plan.2.2.trans d.total
  change D.card ≤ Hypergraph.cliqueExtremalNumber n 3 (3 + 1)
  have := after_cover h c z
  omega

end Sauer.Domains.Paper
