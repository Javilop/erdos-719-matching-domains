import DomJoin
import LinkSchedule

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

open Sauer.Switches

/-- A strategy for applying the test recursively. The core can be
a singleton. Its size records how many points are removed at once.
The continuation is required only for residual families after a
successful maximum packing and full cover in the projected family. -/
inductive Route : ℕ → Family α → Prop where
| empty (r : ℕ) : Route r ∅
| four {H : Family α} (supplied : ByComponents H) : Route 3 H
| step {H : Family α} {A : Finset α} {k r : ℕ}
    (nonempty : A.Nonempty) (scale : A.card+k = r)
    (link : Route k (core A H))
    (rest : ∀ P L, MaximalSize (core A H) P → Uniform k L → Covers (core A H) L →
      L.card ≤ k * P.card → Route r (unpaid H (payments A P L))) : Route r H

variable {k r : ℕ}

/-- A fixed successful choice and its actual residual also suffice. -/
theorem lift_chosen {H M : Family α}
    (sz : Uniform (r+1) H) (n : K.Nonempty) (e : K.card + k = r)
    (m : MaximalSize (core K H) M)
    (s : Uniform k C) (cov : Covers (core K H) C) (cost : C.card ≤ k * M.card)
    (remains : Small.Paid r (unpaid H (payments K M C))) : Small.Paid r H :=
  combine sz e n m.1 m.2.1 s (fun _ x => cov _ (mem_sdiff.mp x).1) cost remains

theorem Route.sound (q : Route r F) (sz : Uniform (r+1) F) : Small.Paid r F := by
  induction q with
  | empty => exact ⟨∅,Subset.rfl,by simp [Packed],∅,by simp [Uniform],by simp [Covers],by simp⟩
  | four h =>
    obtain ⟨P,u,v,L,g,k,h⟩ := h.result
    exact ⟨_,u,v,_,g,h,k⟩
  | @step H A k r n e _ _ left next =>
    obtain ⟨Q,u,v,L,g,h,c⟩ := left (core_size sz e)
    obtain ⟨P,p⟩ := pack_exists (core A H)
    have le := c.trans (Nat.mul_le_mul_left k (p.2.2 _ u v))
    exact lift_chosen sz n e p g h le (next _ _ p g h le (fun _ f => sz _ (mem_filter.mp f).1))

/-- The higher-rank consequence of section 9 under a successful
link strategy, with no bound on n. -/
theorem erdos_719_domain_route {n r : ℕ} {H : Family (Fin n)}
    (h : H.IsUniform r) (q : Route r (simplices H r)) :
    ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) := by
  obtain ⟨P,sub,p,C,cc,hit,ct⟩ := q.sound (fun _ u => (simplex.mp u).1)
  obtain ⟨D,hd,dt⟩ := partition_of_packing h sub p
  have := after_cover h cc hit
  exact ⟨D,hd,by omega⟩

end Sauer.Domains
