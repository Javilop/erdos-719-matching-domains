import DomCharge

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

variable {b : Board α ι} {i j l : ι} {d : Deck α}

open scoped Classical
variable {r s : ι × Finset α}


/-- Reconfigure all domains outside this component and keep the
chosen options minus the component within. -/
theorem Board.Atom.survive (h : b.Atom C) (sep : b.Separated)
    (a : b.Entry i Y T) (c : b.Entry j Z U)
    (s : b.Slot C i Y) (t : b.Slot C j Z) (avoid : ¬Touch T U)
    (l : ι) (m : l ∈ b.active) :
    ∃ E ∈ b.options l, ∃ D ⊆ E,
      Apart D (insert T (insert U (b.doubles C))) ∧
        b.weight l ≤ D.card + b.charge C l := by
  have g := h.same s t
  by_cases rel : b.Linked i l
  · refine ⟨_,b.choice l,b.chosen l \ C,sdiff_subset,?_,b.room _ _⟩
    intro W w R r
    rcases mem_insert.mp r with rfl|r
    · exact a.away sep s m rel w
    rcases mem_insert.mp r with rfl|d
    · exact c.away sep t m (g.symm.trans rel) w
    obtain ⟨u,n⟩ := mem_sdiff.mp w
    exact fun hit => n (h.capture d (mem_biUnion.mpr ⟨l,m,u⟩) hit.symm)
  obtain ⟨M,k,f⟩ := sep.other _ _ a.single _ _ c.single g avoid l m rel
  refine ⟨_,mem_image_of_mem _ k,(b.dom l).lift M,Subset.rfl,?_,?_⟩
  · intro W w R r
    obtain ⟨e,z,rfl⟩ := mem_image.mp w
    rcases mem_insert.mp r with rfl|r
    · exact fun hit => (f _ z).1 hit.symm
    rcases mem_insert.mp r with rfl|d
    · exact fun hit => (f _ z).2 hit.symm
    exact h.remote s m rel ⟨_,k,_,z,rfl⟩ d
  rw [Deck.lift_size k,Board.weight]
  exact Nat.le_add_right _ _

theorem pair_pack (p : Packed I) (u : Alive I U) (t : Alive I T) (ne : ¬Touch T U) :
    Packed (insert T (insert U I)) ∧
    (insert T (insert U I)).card = I.card + 2 := by
  have k : ∀ R ∈ insert U I, ¬Touch R T := by
    intro R r
    rcases mem_insert.mp r with rfl|m
    · exact fun h => ne h.symm
    exact fun h => t _ m h.symm
  have x := p.add (U := U) (fun _ m h => u _ m h.symm)
  have no : U ∉ I := fun m => u _ m (self_touch _)
  have out : T ∉ insert U I := fun m => k _ m (self_touch _)
  exact ⟨x.add k,by rw [card_insert_of_notMem out,card_insert_of_notMem no]⟩

theorem Board.Atom.cross_touch (h : b.Atom C)
    (sep : b.Separated) (max : b.Held)
    (s : b.Slot C i Y) (t : b.Slot C j Z) (p : Packed (b.doubles C))
    (a : T ∈ remain (b.doubles C) (b.list i Y))
    (c : U ∈ remain (b.doubles C) (b.list j Z)) :
    Touch T U := by
  by_contra v
  obtain ⟨e,u⟩ := remains.mp a
  obtain ⟨f,w⟩ := remains.mp c
  have left := Board.list_iff.mp e
  have right := Board.list_iff.mp f
  obtain ⟨pk,n⟩ := pair_pack p w u v
  have sub : insert T (insert U (b.doubles C)) ⊆ b.fam :=
    insert_subset left.inc.left.1 <| insert_subset right.inc.left.1
      fun _ m => (Board.double_at m).1.1
  have k := max.regions.cost sub pk (b.charge C) (h.survive sep left right s t v)
  rw [h.total,n] at k
  have := h.count
  omega

end Sauer.Domains
