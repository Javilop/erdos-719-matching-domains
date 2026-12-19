import DomRawSeparation

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains.Paper
variable {α ι : Type*} [DecidableEq α] [Fintype ι]
variable {F C L A B : Family α} {K V : ι → Finset α} {G M : ι → Family α}
variable {O : ι → List (Family α)} {k : ι → ℕ}
variable {i j l : ι} {T U E D X Y : Finset α}

theorem Data.free (d : Data F K V G O M k) (v : residual F K M T)
    (h : ∀ i, ¬Paper.blocks K O T i) :
    ∃ P ⊆ F, P.card = (∑ i, k i) + 1 ∧
      ∀ U ∈ P, ∀ V ∈ P, U ≠ V → ∀ X : Finset α, X.card = 3 → X ⊆ U → ¬X ⊆ V := by
  have t : d.board.Free T := ⟨d.remains.mpr v,fun i y => h i ((d.blocks v.1).mp y)⟩
  obtain ⟨P,u,q,l⟩ := t.gain
  refine ⟨P,u,by rw [l,d.total],?_⟩
  intro U a W b n X x s z
  exact n (q U a W b ((shared_face (d.sizes _ (u a)) (d.sizes _ (u b))).mpr ⟨X,x,s,z⟩))

theorem Data.alternative (d : Data F K V G O M k)
    (h : (∀ T, residual F K M T → ∃ i, Paper.blocks K O T i) → separation F K G O M) :
    (∃ P ⊆ F, P.card = (∑ i, k i) + 1 ∧
      ∀ U ∈ P, ∀ V ∈ P, U ≠ V → ∀ X : Finset α, X.card = 3 → X ⊆ U → ¬X ⊆ V) ∨
    (∃ C : Family α,
      (∀ X ∈ C, X.card = 3) ∧ C.card ≤ 3 * (∑ i, k i) ∧
      ∀ T ∈ F, ∃ X ∈ C, X ⊆ T) := by
  have s : (∀ T, d.board.Left T → ∃ i, d.board.Block i T) → d.board.Separated := by
    intro w
    refine d.separation_iff.mpr (h ?_)
    intro T t
    obtain ⟨i,u⟩ := w _ (d.remains.mpr t)
    exact ⟨i,(d.blocks t.1).mp u⟩
  rw [←d.total]
  exact matching_domains_literal d.board s

theorem Data.cover (d : Data F K V G O M k)
    (s : separation F K G O M) (m : ∀ P ⊆ F, (∀ U ∈ P, ∀ V ∈ P, U ≠ V → ¬shares U V) → P.card ≤ ∑ i, k i) :
    ∃ C : Family α,
      (∀ X ∈ C, X.card = 3) ∧ C.card ≤ 3 * (∑ i, k i) ∧
      ∀ T ∈ F, ∃ X ∈ C, X ⊆ T := by
  rcases d.alternative (fun _ => s) with ⟨P,h,n,w⟩|r
  · have := m _ h (by
      rintro U a V b g ⟨X,x,t,u⟩
      exact w _ a _ b g X x t u)
    omega
  exact r

end Sauer.Domains.Paper
