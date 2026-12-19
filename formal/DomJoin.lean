import DomOneCore
import Decomposition

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

/-- Each deletion-independent piece uses either a maximal-size
matching-domain product or the single-core case. Indices may be
any small type, for example Fin m. -/
def Supplied (F : Family α) :=
  (∃ (ι : Type) (b : Board α ι), b.fam = F ∧ b.Separated ∧ b.Held) ∨
    (∃ K M, Common K F M)

def ByComponents (F : Family α) :=
  ∃ parts : Finset (Family α), parts.biUnion id = F ∧
    (∀ G ∈ parts, Supplied G) ∧
    ∀ G ∈ parts, ∀ H ∈ parts, G ≠ H → Apart G H

def Result (F : Family α) :=
  ∃ P ⊆ F, Packed P ∧ ∃ L, Uniform 3 L ∧ L.card ≤ 3 * P.card ∧ Covers F L

theorem Supplied.result (h : Supplied F) : Result F := by
  rcases h with ⟨_,b,rfl,s,m⟩|⟨K,M,q⟩
  · obtain ⟨u,v,w⟩ := b.plan
    refine ⟨_,u,v,?_⟩
    rw [w]
    exact m.cover s
  exact ⟨_,q.optimum.1,q.optimum.2.1,one_core q⟩

theorem ByComponents.result (h : ByComponents F) : Result F := by
  classical
  obtain ⟨parts,e,h,k⟩ := h
  have sub (G : Family α) (g : G ∈ parts) : G ⊆ F := by
    rw [← e]
    exact fun _ r => mem_biUnion.mpr ⟨G,g,r⟩
  have pick : ∀ G, ∃ P L : Family α, G ∈ parts →
      P ⊆ G ∧ Packed P ∧ Uniform 3 L ∧ L.card ≤ 3 * P.card ∧ Covers G L := by
    intro G
    by_cases g : G ∈ parts
    · obtain ⟨P,u,v,L,t⟩ := (h G g).result
      exact ⟨P,L,fun _ => ⟨u,v,t⟩⟩
    exact ⟨∅,∅,fun x => (g x).elim⟩
  choose P L z using pick
  obtain ⟨m,p,c⟩ := many_rows (s := parts) (F := F) P
    (fun G g => (z G g).1.trans (sub G g))
    (fun G g => (z G g).2.1)
    (fun G g H a d T t W w => k G g H a d T ((z G g).1 t) W ((z H a).1 w))
  refine ⟨_,m,p,parts.biUnion L,?_,?_,?_⟩
  · intro T t
    obtain ⟨G,g,y⟩ := mem_biUnion.mp t
    exact (z G g).2.2.1 T y
  · rw [c,mul_sum]
    exact card_biUnion_le.trans (sum_le_sum fun G g => (z G g).2.2.2.1)
  · intro T t
    rw [← e] at t
    obtain ⟨G,g,y⟩ := mem_biUnion.mp t
    obtain ⟨W,w,inc⟩ := (z G g).2.2.2.2 T y
    exact ⟨_,mem_biUnion.mpr ⟨G,g,w⟩,inc⟩

/-- Section 9, for the actual family of all tetrahedra on the
given triple system. -/
theorem erdos_719_domains :
    ∀ (n : ℕ) (H : Finset (Finset (Fin n))), ByComponents (simplices H 3) →
    H.IsUniform 3 → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition 3 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n 3 (3 + 1) := by
  intro n H q h
  obtain ⟨M,sub,p,C,uc,c,hit⟩ := q.result
  obtain ⟨D,d,x⟩ := partition_of_packing h sub p
  exact ⟨D,d,by have := after_cover h uc hit; omega⟩

end Sauer.Domains
