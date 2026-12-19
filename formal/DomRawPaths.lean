import DomRawOffers

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains.Paper
variable {α ι : Type*} [DecidableEq α] [Fintype ι]
variable {F C L A B : Family α} {K V : ι → Finset α} {G M : ι → Family α}
variable {O : ι → List (Family α)} {k : ι → ℕ}
variable {i j l : ι} {T U E D X Y : Finset α}

omit [Fintype ι] in
theorem adjacent_sym (h : adjacent F K O M i j) : adjacent F K O M j i := by
  obtain ⟨n,T,q,r⟩ := h
  exact ⟨n.symm,T,q,fun l => (r l).trans or_comm⟩

omit [Fintype ι] in
theorem connected_sym (h : connected F K O M i j) : connected F K O M j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ q ih =>
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (adjacent_sym q)) ih

theorem Data.join (d : Data F K V G O M k) (t : d.board.Left T)
    (u : d.board.Block i T) (v : d.board.Block j T) :
    connected F K O M i j := by
  by_cases n : i = j
  · subst j;exact Relation.ReflTransGen.refl
  apply Relation.ReflTransGen.single
  refine ⟨n,T,d.remains.mp t,?_⟩
  intro l
  rw [←d.blocks t.1]
  constructor
  · intro w
    obtain ⟨e,h,x⟩ := w.2 _ (d.board.dom l).chosen_mem
    exact Board.used t u v n w.1 ⟨_,(d.board.dom l).chosen_mem,e,h,rfl⟩ x
  exact fun g => g.elim (fun p => p.symm ▸ u) (fun p => p.symm ▸ v)

theorem Data.paths (d : Data F K V G O M k) :
    d.board.Linked i j ↔ connected F K O M i j := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | step t v w => exact d.join t v w
    | symm _ ih => exact connected_sym ih
    | trans _ _ r s => exact Relation.ReflTransGen.trans r s
  intro h
  induction h with
  | refl => exact Board.Linked.refl _
  | tail _ w ih =>
    obtain ⟨_,T,u,v⟩ := w
    exact ih.trans (Board.Linked.step (d.remains.mpr u)
      ((d.blocks u.1).mpr ((v _).mpr (.inl rfl))) ((d.blocks u.1).mpr ((v _).mpr (.inr rfl))))

end Sauer.Domains.Paper
