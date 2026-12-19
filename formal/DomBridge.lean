import DomLiteral

set_option autoImplicit false
namespace Sauer.Domains

/-- Literal conclusion and quantifiers of #719, conditioned only on
    the route through links and matching domains. -/
theorem erdos_719_restricted :
    ∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
      Route r (simplices H r) →
      H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
        H.IsCompleteHypergraphDecomposition r D ∧
          D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r _ n H q h
  exact erdos_719_domain_route h q

end Sauer.Domains
