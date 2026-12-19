import DomRawBoard

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains.Paper
variable {α ι : Type*} [DecidableEq α] [Fintype ι]
variable {F C L A B : Family α} {K V : ι → Finset α} {G M : ι → Family α}
variable {O : ι → List (Family α)} {k : ι → ℕ}
variable {i j l : ι} {T U E D X Y : Finset α}

theorem Data.remains (d : Data F K V G O M k) :
    d.board.Left T ↔ residual F K M T := by
  constructor
  · intro r
    refine ⟨r.1,fun i e x v y => r.2 (insert v (K i)) ?_⟩
    exact mem_biUnion.mpr ⟨i,mem_univ i,mem_image.mpr
      ⟨v,mem_biUnion.mpr ⟨e,x,y⟩,rfl⟩⟩
  intro r
  refine ⟨r.1,?_⟩
  intro S s
  obtain ⟨i,_,z⟩ := mem_biUnion.mp s
  obtain ⟨v,w,rfl⟩ := mem_image.mp z
  obtain ⟨e,a,v'⟩ := mem_biUnion.mp w
  exact r.2 i e a v v'

theorem Data.blocks (d : Data F K V G O M k) (t : T ∈ F) :
    d.board.Block i T ↔ blocks K O T i := by
  constructor
  · intro r A a
    obtain ⟨e,h,x⟩ := r.2 A (List.mem_toFinset.mpr a)
    exact ⟨e,h,(shared_face (d.sizes _ t) (d.sizes _ (d.valid i e ((d.listed i _ a).1 h)))).mp x⟩
  intro r
  refine ⟨mem_univ i,?_⟩
  intro A a
  have v : A ∈ O i := List.mem_toFinset.mp a
  obtain ⟨e,h,x⟩ := r A v
  exact ⟨e,h,(shared_face (d.sizes _ t) (d.sizes _ (d.valid i e ((d.listed i _ v).1 h)))).mpr x⟩

theorem Data.solo (d : Data F K V G O M k) :
    d.board.Single i T ↔ single F K O M T i := by
  constructor
  · intro v
    exact ⟨d.remains.mp v.1,(d.blocks v.1.1).mp v.2.1,
      fun j b => v.2.2 _ ((d.blocks v.1.1).mpr b)⟩
  intro v
  exact ⟨d.remains.mpr v.1,(d.blocks v.1.1).mpr v.2.1,
    fun j b => v.2.2 _ ((d.blocks v.1.1).mp b)⟩

end Sauer.Domains.Paper
