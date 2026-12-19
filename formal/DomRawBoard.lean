import DomRawDefinitions

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains.Paper
variable {α ι : Type*} [DecidableEq α] [Fintype ι]
variable {F C L A B : Family α} {K V : ι → Finset α} {G M : ι → Family α}
variable {O : ι → List (Family α)} {k : ι → ℕ}
variable {i j l : ι} {T U E D X Y : Finset α}

def Data.domain (d : Data F K V G O M k) (i : ι) : Deck α where
  core := K i
  offers := (O i).toFinset
  chosen := M i
  two := d.pair i
  chosen_mem := List.mem_toFinset.mpr (d.picked i)
  positive := by rw [(d.listed i _ (d.picked i)).2.1];exact d.positive i
  same := fun A a => (d.listed i A (List.mem_toFinset.mp a)).2.1.trans
    (d.listed i _ (d.picked i)).2.1.symm
  sizes := fun A a e h => (d.graph i e ((d.listed i A (List.mem_toFinset.mp a)).1 h)).1
  outside := fun A a e h => Disjoint.mono_right
    (d.graph i e ((d.listed i A (List.mem_toFinset.mp a)).1 h)).2 (d.away i)
  matching := fun A a => (d.listed i A (List.mem_toFinset.mp a)).2.2
  change := by
    intro A a e h
    obtain ⟨B,b,v⟩ := (d.change i e ((d.listed i A (List.mem_toFinset.mp a)).1 h)).2
    exact ⟨B,List.mem_toFinset.mpr b,v⟩

omit [Fintype ι] in
theorem Data.rows (d : Data F K V G O M k) :
    (d.domain i).Option T ↔ ∃ e ∈ G i, T = K i ∪ e := by
  constructor
  · rintro ⟨A,a,e,h,rfl⟩
    exact ⟨e,(d.listed i A (List.mem_toFinset.mp a)).1 h,rfl⟩
  rintro ⟨e,h,rfl⟩
  obtain ⟨A,a,b⟩ := (d.change i e h).1
  exact ⟨A,List.mem_toFinset.mpr a,e,b,rfl⟩

def Data.board (d : Data F K V G O M k) : Board α ι where
  dom := d.domain
  active := univ
  fam := F
  sizes := d.sizes
  valid := by
    intro i _ T a
    obtain ⟨e,x,rfl⟩ := d.rows.mp a
    exact d.valid i e x
  apart := by
    intro i _ j _ h T a U b
    obtain ⟨e,x,rfl⟩ := d.rows.mp a
    obtain ⟨f,y,rfl⟩ := d.rows.mp b
    exact fun t => d.apart i j h e x f y
      ((shared_face (d.sizes _ (d.valid i e x)) (d.sizes _ (d.valid j f y))).mp t)

theorem Data.total (d : Data F K V G O M k) : d.board.cost = ∑ i, k i :=
  sum_congr rfl fun i _ => (d.listed i _ (d.picked i)).2.1

end Sauer.Domains.Paper
